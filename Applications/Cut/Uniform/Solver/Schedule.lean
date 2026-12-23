import Applications.Cut.Uniform.Solver.PricedState

/-! The game cap pays for every adaptive rate system and one shared walk
supply per turn. The state may also hold the history and the draw tape. -/
noncomputable section
namespace UniformCut.RAM.PricedState
open GraphAlgorithms.Elim Work Conditioning Sides SparseTests
variable {n m d c N : ℕ} {I L : Type} [DecidableEq I]
  (G : GraphAlgorithms.Graph n m) (edges : ∀ e, G.src e ≠ G.dst e)
  (is : List I) (test : I → Side ℝ (List.finRange n))
  (ls : List L) (owner : L → Fin n → Option I) (t : ℝ)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

theorem slots (hd : 1 ≤ d) (cap : N ≤ 5*(bits n ^ d)^3) (c : ℕ) :
    N * (RateLoop.rounds n + 1) ≤ Retry.slots n d c := by
  have h : RateLoop.rounds n ≤ bits n := by simpa using rate_calls vs
  have bound := (Nat.le_self_pow (show d ≠ 0 by omega) (bits n))
  have pos := bits_pos n
  calc
    _ ≤ 5*(bits n ^ d)^3 * (2 * bits n ^ d) := Nat.mul_le_mul cap (by omega)
    _ = 10 * (bits n ^ d)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (show 10 ≤ 400*(3*d+c+4) by omega)

def Schedule (d c N : ℕ) : Prop :=
  let k := Adaptive.confidence n d c
  let p := precision n d c
  ∀ (B : Incidence.Sampler) (w : ℕ),
    Cslib.WordRAM.logWidth 12 (Incidence.Machine.scale n m (logCopies n k)
      (solverBits p 13)) ≤ w →
    ∀ (T : Type), ∃ nn : ∀ s : State n m I T, ∀ e, 0 ≤ weights G is ls owner t s e,
      ∀ (S : Type) (state : S → State n m I T)
        (step : S → RateLoop.Supply n m k → S) (start : S),
        let draw := fun x => RateLoop.trial (system G is ls owner t (state x) (nn (state x)))
          edges (degree G is ls owner t (state x)) B p 13 w k
        let ok := fun x => Valid G edges is test ls owner t (state x) (nn (state x)) p 13 w
          (k := k)
        (SC.DrawLaw.tape draw step N start).mean (fun u => SC.miss (SC.During step ok N start u))
          ≤ ((n:ℝ)^c)⁻¹

theorem schedule {F : Side ℝ vs} (hn : 2 ≤ n) (conn : Network.Connected es G.src G.dst)
    (cert : Clipping.Certificate vs es G.src G.dst G.weight t F)
    (lay : Layout vs is test ls owner) (hd : 1 ≤ d) (cap : N ≤ 5*(bits n ^ d)^3) (c : ℕ) :
    Schedule G edges is test ls owner t d c N := by
  unfold Schedule
  intro k p B w wide T
  have hk := Adaptive.confidence_pos hn d c
  choose nn one using fun s : State n m I T =>
    turn G edges is test ls owner t s hn conn cert lay B 13 w (precision_ge n d c) hk wide
  refine ⟨nn,?_⟩
  intro S state step start draw ok
  have h := SC.DrawLaw.during draw step (I := fun _ => True) (check := ok)
    (ε := (RateLoop.rounds n + 1 : ℝ) * (4 / (k:ℝ))) (by positivity)
    (fun x _ => by simpa only [and_true,draw,ok] using one (state x)) N (s := start) trivial
  apply h.trans
  rw [← mul_assoc]
  apply le_trans _ (Adaptive.confidence_bound hn d c)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast slots hd cap c) (by positivity)

end UniformCut.RAM.PricedState
