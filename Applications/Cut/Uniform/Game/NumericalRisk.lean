import Applications.Cut.Uniform.Game.NumericalRun
import Applications.Cut.Uniform.Reference.Policy
import Algorithms.Matrix.Order.Theory.Argmin

/-! The adaptive numerical controller returns a cut on the original graph.
The per-turn union bound covers solver deadlines, finite sampling, power
tests and sketch tails. No successful numerical trace is assumed. -/
noncomputable section
namespace UniformCut.RAM.Numerical
open GraphAlgorithms.Elim RealCut CutCertificate Sides Observed Work PricedState
variable {n m d c N : ℕ} {I L T : Type} [DecidableEq I] (b : Board n m I L)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

abbrev Labels := Tape.Labels es b.is b.K

def risk (nn : Ready b (Labels b)) (B : Incidence.Sampler) (d c w : ℕ) (i : I) :=
  let k := Adaptive.confidence n d c
  let p := precision n d c
  let s := Tape.initial es b.is b.test b.K i
  let N := limit es b.is b.K
  let law := SC.DrawLaw.tape (draw b nn B p w k) (step b nn p w) N s
  law.mean fun u => SC.miss (∃ Z, answer b.G b.F (output b nn p w N s u) = some Z ∧
    Approximation b.G Z)

theorem budget (hn : 2 ≤ n) (hd : 1 ≤ d) (cap : N ≤ 5*(bits n^d)^3) (c : ℕ) :
    let k := Adaptive.confidence n d c
    (N:ℝ) * ((RateLoop.rounds n + 1 : ℝ) * (4/k) + 5*share (precision n d c)) ≤
      3*((n:ℝ)^c)⁻¹ := by
  intro k
  have np : 0 < n := by omega
  have sol : (N:ℝ) * (RateLoop.rounds n + 1) * (4/k) ≤ ((n:ℝ)^c)⁻¹ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast slots hd cap c) (by positivity))
      (Adaptive.confidence_bound hn d c)
  have a := ample (d := d) (c := c) hn
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := bits n)).le d) cap
  have sampler : 4 * (N:ℝ) * share (precision n d c) ≤ ((n:ℝ)^c)⁻¹ := by
    rw [share,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast a
  rw [mul_add,← mul_assoc]
  nlinarith [show 0 ≤ ((n:ℝ)^c)⁻¹ by positivity]

def initialScore (i : I) := value vs es (clipped b) b.G.src b.G.dst (b.test i)

def firstTest (ne : b.is ≠ []) :=
  MatrixAlgorithms.Order.firstIn b.is (initialScore b) ne

theorem firstTest_le (ne : b.is ≠ []) (j : I) :
    initialScore b (firstTest b ne) ≤ initialScore b j :=
  MatrixAlgorithms.Order.firstIn_le _ _ ne (b.layout.allI j)

def Guarantee (B : Incidence.Sampler) (d c w : ℕ) (loss : ℝ) :=
  ∃ (nn : Ready b (Labels b)) (ne : b.is ≠ []),
    loss = risk b nn B d c w (firstTest b ne) ∧ loss ≤ 3*((n:ℝ)^c)⁻¹

theorem controller (pos : ∀ e, 0 < b.G.weight e) (ne : b.is ≠ [])
    (cov : ∀ S : Side ℝ vs, Covers vs (Start.cut vs es (clipped b) b.G.src b.G.dst S)
      (fun i => Start.cut vs es (clipped b) b.G.src b.G.dst (b.test i)) b.K)
    (hd : 1 ≤ d) (cap : limit es b.is b.K ≤ 5*(bits n^d)^3)
    (B : Incidence.Sampler) (c w : ℕ)
    (wide : Wide n m (Adaptive.confidence n d c) (precision n d c) w) :
    ∃ loss, Guarantee b B d c w loss := by
  let k := Adaptive.confidence n d c
  let p := precision n d c
  let N := limit es b.is b.K
  let i := firstTest b ne
  have correct := safe_run_of_best (graph b.G b.edges) (by simpa using b.hn) b.conn pos
    b.cert b.is b.test b.K i (firstTest_le b ne) b.layout.allI b.lower cov
  let start := Tape.initial es b.is b.test b.K i
  have kp := Adaptive.confidence_pos b.hn d c
  have nn : Ready b (Labels b) := by
    intro s
    obtain ⟨h,_⟩ := turn b.G b.edges b.is b.test b.ls b.owner b.t s b.hn b.conn b.cert
      b.layout B 13 w (precision_ge n d c) kp wide
    exact h
  refine ⟨_,nn,ne,rfl,?_⟩
  have h := SC.DrawLaw.during (draw b nn B p w k) (step b nn p w)
    (I := fun _ => True) (check := fun x u => Progress b x (step b nn p w x u))
    (ε := (RateLoop.rounds n + 1 : ℝ)*(4/k) + 5*share p) (by
      have := share_pos p
      positivity)
    (fun x _ => by simpa only [and_true] using local_risk b nn B w d c kp wide x)
    N (s := start) trivial
  refine le_trans ?_ (h.trans (budget b.hn hd cap c))
  apply SC.DrawLaw.mono
  intro u
  have imp : SC.During (step b nn p w) (fun x y => Progress b x (step b nn p w x y)) N start u →
      ∃ Z, answer b.G b.F (output b nn p w N start u) = some Z ∧ Approximation b.G Z := by
    intro ok
    obtain ⟨Y,eq,good⟩ := correct (fun _ => True) _ (replay b nn p w N start u ok)
      (fun _ _ => trivial)
    exact ⟨_,by rw [answer,eq]; rfl,(accurate_iff b.G _).mp good⟩
  unfold SC.miss
  split_ifs <;> norm_num
  exact absurd (imp (by assumption)) (by assumption)

end UniformCut.RAM.Numerical
