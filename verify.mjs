import assert from 'node:assert/strict';

// Run with node verify.mjs
// Permutations are zero-based arrays. Cycle labels omit fixed points.
// All polynomial coefficients are stored in ascending degree.

const PERIOD = 420;
const key = p => p.join('');
const compose = (p, q) => q.map(i => p[i]);

function* permutations(xs) {
  if (xs.length === 0) {
    yield [];
    return;
  }
  for (const x of xs) {
    for (const tail of permutations(xs.filter(y => y !== x))) {
      yield [x, ...tail];
    }
  }
}

function isEven(p) {
  let inversions = 0;
  for (let i = 0; i < p.length; ++i) {
    for (let j = i + 1; j < p.length; ++j) {
      if (p[i] > p[j]) ++inversions;
    }
  }
  return inversions % 2 === 0;
}

function cycleType(p) {
  const seen = new Set();
  const lengths = [];
  for (let i = 0; i < p.length; ++i) {
    if (seen.has(i)) continue;
    let x = i, length = 0;
    do {
      seen.add(x);
      x = p[x];
      ++length;
    } while (x !== i);
    if (length > 1) lengths.push(length);
  }
  return lengths.sort((a, b) => b - a).join(' ') || '1';
}

function subsetMasks(n) {
  const sets = [[], [], [], []];
  for (let mask = 0; mask < (1 << n); ++mask) {
    let size = 0;
    for (let x = mask; x; x &= x - 1) ++size;
    if (size <= 3) sets[size].push(mask);
  }
  return sets;
}

function image(p, mask) {
  let result = 0;
  for (let i = 0; i < p.length; ++i) {
    if (mask & (1 << i)) result |= 1 << p[i];
  }
  return result;
}

function fixedCounts(p, sets) {
  return sets.map(masks =>
    masks.reduce((count, m) => count + Number(image(p, m) === m), 0)
  );
}

// Newton identities for det(I - T A).
// The same coefficient list gives det(X I - A) in descending degree.
// k c_k = -sum_{i=1}^k tr(A^i) c_{k-i}.

function newton(degree, trace) {
  const s = Array.from(
    { length: degree + 1 },
    (_, k) => BigInt(trace(k))
  );
  assert.equal(s[0], BigInt(degree));

  const c = [1n];
  for (let k = 1; k <= degree; ++k) {
    let numerator = 0n;
    for (let i = 1; i <= k; ++i) {
      numerator -= s[i] * c[k - i];
    }
    const divisor = BigInt(k);
    assert.equal(numerator % divisor, 0n, `Newton division at k=${k}`);
    c.push(numerator / divisor);
  }
  return c;
}

const same = (a, b) =>
  a.length === b.length && a.every((x, i) => x === b[i]);

const congruent3 = (a, b) =>
  a.length === b.length && a.every((x, i) => (x - b[i]) % 3n === 0n);

// Independent polynomial check. A subset orbit of length L contributes
// exactly 1 - T^L to the polynomial of the permutation action.

function timesSubsetPolynomial(base, p, masks) {
  const c = base.slice();
  const seen = new Set();

  for (const m of masks) {
    if (seen.has(m)) continue;
    let x = m, length = 0;
    do {
      seen.add(x);
      x = image(p, x);
      ++length;
    } while (x !== m);

    const oldLength = c.length;
    c.push(...Array(length).fill(0n));
    for (let i = oldLength - 1; i >= 0; --i) {
      c[i + length] -= c[i];
    }
  }
  assert.equal(seen.size, masks.length);
  return c;
}

// Exact division by 1 + b T + T^2, checking both residual coefficients.

function stripQuadratic(poly, b) {
  const q = poly.slice();
  for (let i = 0; i + 2 < q.length; ++i) {
    q[i + 1] -= b * q[i];
    q[i + 2] -= q[i];
  }
  assert.equal(q.pop(), 0n);
  assert.equal(q.pop(), 0n);
  return q;
}

const traceAt = (g, k) => g.sequence[k % g.sequence.length];

// Compute fixed subsets directly for every permutation. Form powers by
// actual composition until the identity recurs. No character table or
// predicted matching criterion enters the polynomial computation.

function enumerate(n, firstIndex, degree) {
  const symbols = Array.from({ length: n }, (_, i) => i);
  const sets = subsetMasks(n);
  const indices = [firstIndex, 3];
  const all = new Map();

  assert.deepEqual(
    sets.map(s => s.length),
    n === 7 ? [1, 7, 21, 35] : [1, 6, 15, 20]
  );

  for (const p of permutations(symbols)) {
    const f = fixedCounts(p, sets);
    const t = indices.map(j => f[j] - f[j - 1]);
    assert.ok(!all.has(key(p)));
    all.set(key(p), { p, f, t, even: isEven(p) });
  }

  assert.equal(all.size, n === 7 ? 5040 : 720);
  const identity = all.get(key(symbols));
  assert.deepEqual(identity.t, [degree, degree]);

  const group = [...all.values()].filter(g => n === 7 || g.even);

  for (const g of group) {
    const label = `permutation ${key(g.p)}`;
    g.sequence = [];
    let h = identity;
    do {
      g.sequence.push(h.t);
      h = all.get(key(compose(g.p, h.p)));
    } while (h !== identity);

    const order = g.sequence.length;
    assert.equal(PERIOD % order, 0, label);
    assert.deepEqual(traceAt(g, 1), g.t, label);

    g.poly = indices.map((j, i) => {
      const c = newton(degree, k => traceAt(g, k)[i]);

      // Verify P_{F_j-F_{j-1}} P_{F_{j-1}} = P_{F_j}
      // directly from the separate subset permutation actions.
      assert.deepEqual(
        timesSubsetPolynomial(c, g.p, sets[j - 1]),
        timesSubsetPolynomial([1n], g.p, sets[j]),
        label
      );
      return c;
    });

    const [A, B] = g.poly;
    const [a, b] = g.t;
    g.match = same(A, B);

    const leading = degree % 2 === 0 ? 1n : -1n;
    assert.equal(A[degree], leading, label);
    assert.equal(B[degree], g.even ? leading : -leading, label);

    // Check both directions of every matching criterion.
    assert.equal(g.match, g.even && order % 3 !== 0, label);
    assert.equal(g.match, a === b, label);
    assert.equal(g.match, g.sequence.every(([x, y]) => x === y), label);
    assert.equal(congruent3(A, B), g.even, label);

    const t140 = traceAt(g, 140);
    if (order % 3 !== 0) {
      assert.deepEqual(t140, [degree, degree], label);
    } else {
      assert.deepEqual([...t140].sort((x, y) => x - y), [-1, 2], label);
    }

    if (!g.even) continue;

    assert.equal(Math.abs(a) === Math.abs(b), g.match, label);
    assert.deepEqual(t140, g.match ? [degree, degree] : g.t, label);
    assert.equal(t140[0] === t140[1], g.match, label);

    // One full period verifies the exceptional trace law for every power.
    for (let k = 1; k <= order; ++k) {
      const [x, y] = traceAt(g, k);
      if (g.match || k % 3 === 0) {
        assert.equal(x, y, label);
      } else {
        assert.deepEqual([x, y], [a, b], label);
        assert.equal(Math.abs(x - y), 3, label);
      }
    }

    if (!g.match) {
      const i = a === 2 ? 0 : 1;
      assert.equal(g.t[i], 2, label);
      assert.equal(g.t[1 - i], -1, label);

      // The unmatched factors are (1-T)^2 and 1+T+T^2.
      // They are coprime, so the common factor has degree exactly d-2.
      const commonA = stripQuadratic(g.poly[i], -2n);
      const commonB = stripQuadratic(g.poly[1 - i], 1n);
      assert.deepEqual(commonA, commonB, label);
      assert.equal(commonA.length - 1, degree - 2, label);
      assert.notEqual(commonA[degree - 2], 0n, label);
    }
  }

  // Recompute cubes by composition and inspect their actual polynomials.
  for (const g of group) {
    const cube = all.get(key(compose(g.p, compose(g.p, g.p))));
    assert.equal(cube.match, g.even);
    assert.deepEqual(cube.t, traceAt(g, 3));
    for (const i of [0, 1]) {
      assert.ok(congruent3(g.poly[i], cube.poly[i]));
    }
  }

  return group;
}

// Construct genuine conjugacy classes inside the supplied group.
// In particular this discovers the alternating-group class splits.

function conjugacyClasses(group) {
  const lookup = new Map(group.map(g => [key(g.p), g]));
  const unseen = new Set(group);
  const classes = [];

  for (const g of group) {
    if (!unseen.has(g)) continue;
    const orbit = new Set();

    for (const { p: h } of group) {
      const q = Array(h.length);
      // q = h g h^{-1}
      for (let i = 0; i < h.length; ++i) q[h[i]] = h[g.p[i]];
      orbit.add(lookup.get(key(q)));
    }

    const type = cycleType(g.p);
    for (const x of orbit) {
      assert.ok(unseen.delete(x), 'Conjugacy classes must partition the group');
      assert.equal(cycleType(x.p), type);
      assert.deepEqual(x.f, g.f);
      assert.deepEqual(x.sequence, g.sequence);
      assert.deepEqual(x.poly, g.poly);
      assert.equal(x.match, g.match);
    }
    classes.push({ ...g, type, size: orbit.size });
  }

  assert.equal(unseen.size, 0);
  assert.equal(classes.reduce((s, c) => s + c.size, 0), group.length);
  return classes;
}

function checkGroup(name, group, order, expectedRows, numerator, denominator) {
  assert.equal(group.length, order, name);
  const classes = conjugacyClasses(group);
  const rows = classes.map(c => [c.type, c.size, ...c.t]);
  const byType = (a, b) => a[0].localeCompare(b[0]);

  assert.deepEqual(rows.sort(byType), expectedRows.slice().sort(byType), name);

  // Direct sums over group elements. No class weights are needed here.
  // Check the complete Gram matrices of F_0,...,F_3 and of the pair.
  for (const field of ['f', 't']) {
    const width = group[0][field].length;
    for (let i = 0; i < width; ++i) {
      for (let j = 0; j < width; ++j) {
        const sum = group.reduce(
          (s, g) => s + g[field][i] * g[field][j], 0
        );
        const expected = field === 'f'
          ? Math.min(i, j) + 1
          : Number(i === j);
        assert.equal(sum, order * expected, `${name} Gram ${field}[${i},${j}]`);
      }
    }
  }

  const hits = group.filter(g => g.match).length;
  const mod3Hits = group.filter(g => congruent3(...g.poly)).length;
  assert.equal(hits * denominator, order * numerator);
  assert.equal(mod3Hits, name === 'S7' ? order / 2 : order);

  console.log(
    `${name} | dimension ${group[0].sequence[0][0]} | ` +
    `${classes.length} classes | ${hits}/${order} = ${numerator}/${denominator} ` +
    `equal | ${order - hits} unequal | ${mod3Hits} congruent mod 3`
  );
  return classes;
}

// Expected rows contain cycle type, class size, and the two traces.
// These data are used only after the exhaustive computations.

const common7 = [
  ['1',     1, 14, 14],
  ['2 2', 105,  2,  2],
  ['4 2', 630,  0,  0],
  ['5',   504, -1, -1],
  ['3',    70,  2, -1],
  ['3 2 2', 210, 2, -1],
  ['3 3', 280, -1,  2],
];

const S7 = enumerate(7, 2, 14);

checkGroup('S7', S7, 5040, [
  ...common7,
  ['7',     720,  0,  0],
  ['2',      21,  6,  4],
  ['2 2 2', 105,  2,  0],
  ['3 2',   420,  0,  1],
  ['4',     210,  0, -2],
  ['4 3',   420,  0,  1],
  ['5 2',   504,  1, -1],
  ['6',     840, -1,  0],
], 7, 18);

const A7 = S7.filter(g => g.even);
const classes7 = checkGroup('A7', A7, 2520, [
  ...common7,
  ['7', 360, 0, 0],
  ['7', 360, 0, 0],
], 7, 9);

const A6 = enumerate(6, 1, 5);

checkGroup('A6', A6, 360, [
  ['1',     1,  5,  5],
  ['2 2',  45,  1,  1],
  ['4 2',  90, -1, -1],
  ['5',    72,  0,  0],
  ['5',    72,  0,  0],
  ['3',    40,  2, -1],
  ['3 3',  40, -1,  2],
], 7, 9);

const countTrace = (a, b) =>
  A7.filter(g => g.t[0] === a && g.t[1] === b).length;

assert.equal(countTrace(2, -1), 280);
assert.equal(countTrace(-1, 2), 280);
assert.equal(countTrace(0, 0), 1350);
assert.equal(A7.filter(g => g.t[0] !== 0 && g.t[1] !== 0).length, 1170);
assert.equal(1170 * 28, 2520 * 13);

const matchingOrders = [...new Set(
  A7.filter(g => g.match).map(g => g.sequence.length)
)].sort((a, b) => a - b);

assert.deepEqual(matchingOrders, [1, 2, 4, 5, 7]);
assert.equal(
  Array.from({ length: 140 }, (_, i) => i + 1)
    .find(k => matchingOrders.every(m => k % m === 0)),
  140
);

console.log('A7 | exceptional traces (2,-1) and (-1,2) occur 280 times each');
console.log('A7 | common nonzero trace probability 1170/2520 = 13/28');
console.log('Subset Gram matrices, determinants, exceptional factors and powers verified');

// Four external tensor products on A7 x A7.
// Compare all six unordered pairs of words on all 9^2 ordered class pairs.
// The matching count comes directly from comparing complete power traces.
// The balance criterion and degree-196 polynomials are separate checks.

function checkTensors(classes) {
  const words = [[0, 0], [0, 1], [1, 0], [1, 1]];
  const trials = [];
  const gram = words.map(() => words.map(() => 0n));

  for (let i = 0; i < words.length; ++i) {
    for (let j = i + 1; j < words.length; ++j) {
      const d = words[i].filter((bit, k) => bit !== words[j][k]).length;
      trials.push({ i, j, d, full: 0, first: 0, zeroCorrection: 0 });
    }
  }

  let total = 0;
  let classPairs = 0;

  for (const g of classes) {
    for (const h of classes) {
      ++classPairs;
      const weight = g.size * h.size;
      total += weight;

      const traces = words.map(([a, b]) =>
        Array.from({ length: PERIOD + 1 }, (_, k) =>
          BigInt(traceAt(g, k)[a]) * BigInt(traceAt(h, k)[b])
        )
      );

      const polys = traces.map(t => newton(196, k => t[k]));

      for (let i = 0; i < words.length; ++i) {
        assert.equal(traces[i][0], 196n);
        assert.equal(traces[i][PERIOD], 196n);
        assert.notEqual(traces[i][140], 0n);
        assert.equal(polys[i][196], 1n);

        for (let j = 0; j < words.length; ++j) {
          gram[i][j] += BigInt(weight) * traces[i][1] * traces[j][1];
        }
      }

      for (const trial of trials) {
        const { i, j } = trial;
        const x = traces[i], y = traces[j];

        let allPowersEqual = true;
        for (let k = 1; k <= PERIOD; ++k) {
          if (x[k] !== y[k]) allPowersEqual = false;
        }

        if (allPowersEqual) trial.full += weight;
        if (x[1] === y[1]) trial.first += weight;
        if (x[1] === y[1] && !allPowersEqual) {
          trial.zeroCorrection += weight;
        }

        assert.equal(same(polys[i], polys[j]), allPowersEqual);
        assert.ok(congruent3(polys[i], polys[j]));

        // Test the predicted signed balance independently of the power count.
        const [a, b] = words[i];
        const [c, e] = words[j];
        const balance = (g.t[a] - g.t[c] + h.t[b] - h.t[e]) / 3;
        assert.ok(Number.isInteger(balance));

        const factor = (-2n) ** BigInt(Math.abs(balance));
        const left = balance < 0 ? y : x;
        const right = balance < 0 ? x : y;

        for (let k = 1; k <= PERIOD; ++k) {
          assert.equal(left[k], k % 3 === 0 ? right[k] : factor * right[k]);
        }

        assert.equal(allPowersEqual, balance === 0);
        assert.equal(allPowersEqual, x[140] === y[140]);
        assert.equal(allPowersEqual, x[140] ** 2n === y[140] ** 2n);

        // Ordinary traces can agree solely because both vanish.
        assert.equal(x[1] === 0n, y[1] === 0n);
        assert.equal(x[1] === y[1], allPowersEqual || x[1] === 0n);
      }
    }
  }

  assert.equal(classPairs, 81);
  assert.equal(total, 2520 ** 2);

  for (let i = 0; i < words.length; ++i) {
    for (let j = 0; j < words.length; ++j) {
      assert.equal(gram[i][j], i === j ? BigInt(total) : 0n);
    }
  }

  // Hamming distance, polynomial fraction, ordinary trace fraction.
  for (const [d, pn, pd, tn, td] of [
    [1, 7, 9, 113, 126],
    [2, 51, 81, 164, 189],
  ]) {
    const cases = trials.filter(t => t.d === d);
    assert.equal(cases.length, d === 1 ? 4 : 2);

    for (const t of cases) {
      assert.equal(t.full * pd, total * pn);
      assert.equal(t.first * td, total * tn);
      assert.equal(t.zeroCorrection, t.first - t.full);
      assert.equal(t.zeroCorrection, d === 1 ? 756000 : 1512000);
    }

    const { full, first } = cases[0];
    console.log(
      `A7 x A7 | d=${d} | polynomial ${full}/${total} = ${pn}/${pd} | ` +
      `ordinary trace ${first}/${total} = ${tn}/${td}`
    );
  }

  console.log(
    'Tensor products | 81 weighted class pairs | all 420 powers | ' +
    'degree-196 polynomials and power-140 detection verified'
  );
}

checkTensors(classes7);

// Exhaustive monic trial division over F_p.
// The first divisor found in increasing degree is irreducible.
// If none exists through half the degree, the input is irreducible.

function factorFinite(f, p) {
  for (let d = 1; 2 * d < f.length; ++d) {
    for (let code = 0; code < p ** d; ++code) {
      const divisor = Array.from(
        { length: d },
        (_, i) => Math.floor(code / p ** i) % p
      );
      divisor.push(1);

      const remainder = f.slice();
      const quotient = Array(f.length - d).fill(0);

      for (let i = quotient.length - 1; i >= 0; --i) {
        quotient[i] = remainder[i + d];
        for (let j = 0; j <= d; ++j) {
          remainder[i + j] =
            (remainder[i + j] + p * p - quotient[i] * divisor[j]) % p;
        }
      }

      if (remainder.every(x => x === 0)) {
        return [divisor, ...factorFinite(quotient, p)];
      }
    }
  }
  return [f];
}

for (const [n, p, expected] of [
  [7, 2, [[1, 1, 0, 0, 0, 0, 0, 1]]],
  [7, 3, [[2, 1, 1], [1, 2, 0, 2, 2, 1]]],
  [5, 2, [[1, 1, 1], [1, 0, 1, 1]]],
  [5, 3, [[2, 2, 0, 0, 0, 1]]],
]) {
  const f = Array(n + 1).fill(0);
  f[0] = f[1] = p - 1;
  f[n] = 1;

  const factors = factorFinite(f, p);
  assert.deepEqual(factors, expected);

  const degrees = factors.map(q => q.length - 1);
  assert.equal(degrees.reduce((a, b) => a + b, 0), n);
  console.log(`x^${n}-x-1 mod ${p} | factor degrees (${degrees.join(',')})`);
}

console.log('All exhaustive finite checks passed.');
