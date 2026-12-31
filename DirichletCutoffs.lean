import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Boundary signs for the rational function in DirichletCutoffs.md.
The coefficient of each real power in num is twice the one in J.
The real part of (x - i y)^j is written in terms of Y = y^2.
-/

noncomputable section
namespace DirichletCutoffs

def num (x Y : ℝ) :=
    2*x*(x^2+Y)^8 +
    7*(x^2-Y)*(x^2+Y)^7 +
    29*(x^3-3*x*Y)*(x^2+Y)^6 -
    10*(x^4-6*x^2*Y+Y^2)*(x^2+Y)^5 +
    1760*(x^5-10*x^3*Y+5*x*Y^2)*(x^2+Y)^4 -
    12260*(x^6-15*x^4*Y+15*x^2*Y^2-Y^3)*(x^2+Y)^3 +
    72290*(x^7-21*x^5*Y+35*x^3*Y^2-7*x*Y^3)*(x^2+Y)^2 -
    209380*(x^8-28*x^6*Y+70*x^4*Y^2-28*x^2*Y^3+Y^4)*(x^2+Y) +
    211680*(x^9-36*x^7*Y+126*x^5*Y^2-84*x^3*Y^3+9*x*Y^4)

def den (x Y : ℝ) := (x^2+Y)^9

def paired (x z Y : ℝ) := num x Y / den x Y + num z Y / den z Y

def margin (x z Y : ℝ) := -(num x Y * den z Y + num z Y * den x Y)

theorem paired_neg (x z Y : ℝ) (hY : 0 < Y) (hc : 0 < margin x z Y) :
    paired x z Y < 0 := by
  have hx : 0 < den x Y := by unfold den; positivity
  have hz : 0 < den z Y := by unfold den; positivity
  unfold paired
  rw [div_add_div _ _ hx.ne' hz.ne']
  apply div_neg_of_neg_of_pos _ (mul_pos hx hz)
  unfold margin at hc
  linarith

set_option maxHeartbeats 3000000

private def leftCert (u v : ℝ) :=
    3395664523339537264639*v^16 +
    150746597833082973962224*u*v^15 +
    2676695112338278636830600*u^2*v^14 +
    26790339363790658404597200*u^3*v^13 +
    173438519656148222486280420*u^4*v^12 +
    779436213704334729953849072*u^5*v^11 +
    2529448000179870461176815800*u^6*v^10 +
    6055362346391434356539691856*u^7*v^9 +
    10784326599563699559179431354*u^8*v^8 +
    14248859033704463545938416464*u^9*v^7 +
    13759672489252936626166898872*u^10*v^6 +
    9412146279370771715608751856*u^11*v^5 +
    4304190785358680471111137508*u^12*v^4 +
    1179558177725770471744355792*u^13*v^3 +
    156061601036486812467412872*u^14*v^2 +
    10763503760574602736189424*u^15*v +
    3253830563094474069503999*u^16

private theorem leftCert_pos (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ leftCert u v := by
  unfold leftCert
  positivity

private def midCert (u v : ℝ) :=
    3253830563094474069503999*v^16 +
    258550215254196496991436784*u*v^15 +
    13114511366221727060657356680*u^2*v^14 +
    370437713797948588946746162640*u^3*v^13 +
    6356561610747021228675095754980*u^4*v^12 +
    72318250621909175902233807662832*u^5*v^11 +
    577356751891196340837237025579192*u^6*v^10 +
    3345697973704285133223030206862160*u^7*v^9 +
    14322196839034256171165129224793530*u^8*v^8 +
    45504277849127802385947643593102160*u^9*v^7 +
    106485304024295793459817435450974392*u^10*v^6 +
    179475159592186081140419158943739632*u^11*v^5 +
    208463832893937307101420550106314980*u^12*v^4 +
    153468765373390693819523537025842640*u^13*v^3 +
    60159290268258645651608611812556680*u^14*v^2 +
    8053175683531749145096459008819184*u^15*v +
    710433395425867631998332880793599*u^16

private theorem midCert_pos (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ midCert u v := by
  unfold midCert
  positivity

private def tailCert (u : ℝ) :=
    710433395425867631998332880793600*u^0 +
    41421983041026662085960838548480*u^1 +
    3845884760372894424212761308672*u^2 +
    470743267675551873021357901696*u^3 +
    32144998562488483177785039984*u^4 +
    1330596025651881938736382364*u^5 +
    37093041359603051562513104*u^6 +
    741014663894881581507490*u^7 +
    10989879514401828639865*u^8 +
    123287161318456871695*u^9 +
    1053302081297024125*u^10 +
    6828747326990125*u^11 +
    33100007678673*u^12 +
    116392434589*u^13 +
    280806971*u^14 +
    416201*u^15 +
    286*u^16

theorem vertical (Y : ℝ) (hY : 4 ≤ Y) : paired 4 3 Y < 0 := by
  apply paired_neg _ _ _ (by linarith)
  by_cases h20 : Y ≤ 20
  · have h : 16^16 * (margin 4 3 Y - 1) = leftCert (Y-4) (20-Y) := by
      unfold margin den num leftCert
      ring
    have hn := leftCert_pos (Y-4) (20-Y) (by linarith) (by linarith)
    linarith only [h, hn]
  by_cases h100 : Y ≤ 100
  · have h : 80^16 * (margin 4 3 Y - 1) = midCert (Y-20) (100-Y) := by
      unfold margin den num midCert
      ring
    have hn := midCert_pos (Y-20) (100-Y) (by linarith) (by linarith)
    linarith only [h, hn]
  · have h : margin 4 3 Y = tailCert (Y-100) := by
      unfold margin den num tailCert
      ring
    have hn : 0 < Y-100 := by linarith
    rw [h]
    unfold tailCert
    positivity

private def baseCert (u v : ℝ) :=
    14584268075930741255397802246144*v^16 +
    219760538616104517990074510475264*u*v^15 +
    1545502285006907656493015257579520*u^2*v^14 +
    6729329689524015185584148656947200*u^3*v^13 +
    20288252160130872203458724463902720*u^4*v^12 +
    44865089605307635430466600526938112*u^5*v^11 +
    75181925713916205948928396512722944*u^6*v^10 +
    97222181665173931952176207258189824*u^7*v^9 +
    97831427870381768197279402953801728*u^8*v^8 +
    76619165473380552045513430975774720*u^9*v^7 +
    46336501955399145066429216874053632*u^10*v^6 +
    21262650457199180639537515013998592*u^11*v^5 +
    7174512003399414540592509198138880*u^12*v^4 +
    1684953461854622476722132459274240*u^13*v^3 +
    248178952612633014469133677924480*u^14*v^2 +
    17918281089287716284555563335764*u^15*v +
    163963222452595368868224563954*u^16

private theorem baseCert_pos (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ baseCert u v := by
  unfold baseCert
  positivity

theorem horizontal (h : ℝ) (lo : 0 ≤ h) (hi : h ≤ 1) :
    paired (4-h) (3+h) 4 < 0 := by
  apply paired_neg _ _ _ (by norm_num)
  let u := 4*h*(1-h)
  have hu : 0 ≤ u := mul_nonneg (by positivity) (by linarith)
  have hv : 0 ≤ 1-u := by unfold u; nlinarith [sq_nonneg (2*h-1)]
  have hc : 4^16 * (margin (4-h) (3+h) 4 - 1) = baseCert u (1-u) := by
    unfold margin den num baseCert u
    ring
  have hn := baseCert_pos u (1-u) hu hv
  linarith only [hc, hn]

end DirichletCutoffs

#print axioms DirichletCutoffs.paired_neg
#print axioms DirichletCutoffs.vertical
#print axioms DirichletCutoffs.horizontal
