'use strict'
// Usage: node SunPointChecks.cjs
// No input tables are needed. Set CXX to the executable path if necessary.
const assert = require('node:assert/strict')
const {execFileSync} = require('node:child_process')
const fs = require('node:fs')
const os = require('node:os')
const path = require('node:path')
const tmp = fs.mkdtempSync(path.join(os.tmpdir(),'sun-point-'))
const source = file => path.join(__dirname,'Sun'+file)
const run = (program,args) => execFileSync(program,args,{
  cwd:tmp, encoding:'utf8', windowsHide:true, stdio:['ignore','pipe','inherit']
}).replace(/\r\n?/g,'\n')
function test(name,pattern,output) {
  console.log('Checking Sun'+name)
  let result
  if(name.endsWith('.cpp')) {
    const exe = path.join(tmp,path.basename(name,'.cpp')+(process.platform==='win32'?'.exe':''))
    run(process.env.CXX || 'g++',[
      '-std=gnu++17','-O3','-Wall','-Wextra','-Wconversion',source(name),'-o',exe
    ])
    result = run(exe,[])
  } else {
    result = run(process.execPath,[source(name)])
  }
  assert.match(result,pattern)
  if(output) fs.writeFileSync(path.join(tmp,output),result,{flag:'wx'})
  console.log(result.trimEnd())
}
try {
  test('Finite.cpp',/OK covered=536867834 ties=1\n$/)
  test('Large.cjs',/R7\(z\) polynomials 8192 degree 20\nOK\n$/)
  test('Blocks.cpp',/W\(N-1\)=62797201 +A\(N-1\)=135741\n$/)
  assert.equal(fs.statSync(path.join(tmp,'blocks.bin')).size,1900784)
  test('Upper.cpp',/through 17179869183, W=-1980476301, cap=9781\/10000 /)
  test('Hybrid.cpp',/^29 3435542\n(?:\d+ \d+\n){22}52 108276\n$/,'hybrid.txt')
  test('Critical.cjs',/2305538 102 240 5443 89209 12156\n$/)
  test('Budgets.cjs',/^839 closed bands with denominator 3000000000\n$/)
  const rows = fs.readFileSync(path.join(tmp,'budgets.txt'),'utf8').trimEnd().split('\n')
  assert.equal(rows.length,839)
  assert.equal(rows[0],'30000 30375 74002')
  assert.equal(rows.at(-1),'994484816 1000000000 63772397')
  test('Cubic.cpp',/maximum scaled by 3000000000 = 2998931498\n$/)
  console.log('All SunPoint finite checks passed.')
} finally {
  fs.rmSync(tmp,{recursive:true,force:true})
}
