import Algorithms.Foundations.Probability.Trajectory
import Algorithms.Graph.FairFlow.Theory.Hierarchy
import Algorithms.Graph.Congestion.Theory.Maximum

/-! The hierarchy with the scheduled fair algorithm, and its use
for a final approximate maximum flow on the original graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  [DecidableEq E] (G : Network V E) (b : ℕ)
open SC

def computedCalls (t : Tape V b (confidence b b)) :=
  letI : FairRoutine V E := computedRoutine b
  let k := confidence b b
  During (G.advance b k) (fun s a =>
    ∀ U ∈ (G.trial s.1 b k (depth b) univ a).2, G.ComputedVisit b s.1 U) b ([],[]) t

def partitions (t : Tape V b (confidence b b)) :=
  letI : FairRoutine V E := computedRoutine b
  levels id (G.generate b (confidence b b) t).1

variable {G b} {ps : List (V → V)} {K ε : ℝ} {s t : V} {X Y : ℕ}

theorem Input.computed (g : G.Input b) :
    let K := qualityBound b (confidence b b)
    risk (fun u : Tape V b (confidence b b) =>
      let ps := G.partitions b u
      G.computedCalls b u ∧ memberships univ ps = (b+1)*Fintype.card V ∧
        G.Approximates ps K ∧ K ≤ 2^56*(b:ℝ)^7) ≤ 1/2^b := by
  let : FairRoutine V E := computedRoutine b
  apply le_trans _ g.approximator
  apply risk_mono
  rintro u ⟨_,size,good,bound,visits,_⟩
  exact ⟨visits.mono fun _ _ ok U m => (ok U m).computed g,size,good,bound⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Input.ratio (g : G.Input b) : G.Ratio b :=
  fun e => g.vol.le.trans (le_mul_of_one_le_right (by positivity) (g.unit e))

def testsAt (ps : List (V → V)) (i : Fin ps.length × V) := block (ps.get i.1) i.2

omit [DecidableEq E] in
theorem Approximates.controls (h : G.Approximates ps K) : G.Controls (testsAt ps) K := by
  intro d _ tests
  rw [← one_mul K]
  apply h.upper d 1 zero_le_one
  intro P m x
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  rw [one_mul]
  exact tests (i,x)

def solveWith (G : Network V E) (ps : List (V → V)) (s t : V) (L X Y : ℕ) :=
  let (S,f) := G.fairAlgorithm (testsAt ps) s t L X Y
  (S,G.sent S f,f)

theorem Approximates.solveWith (h : G.Approximates ps K) (ratio : G.Ratio b)
    (ne : s ≠ t) (xp : 0 < X) (qual : K ≤ X) (yp : 0 < Y)
    (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let (S,q,f) := G.solveWith ps s t b X Y
    Separates s t S ∧ G.ApproxMax s t ε q f ∧ G.cut S ≤ (1+ε)*q := by
  have fair := h.controls.fairAlgorithm ne ratio xp qual yp pos hi inv
  unfold Network.solveWith
  generalize G.fairAlgorithm (testsAt ps) s t b X Y = z at fair ⊢
  cases z with
  | mk S f =>
    change G.Fair s t (1+ε) S f at fair
    obtain ⟨q,ans,cut⟩ := fair.value pos.le
    exact ⟨fair.sep,by rw [G.sent_eq s t S f fair.sep ans.2.2.1]; exact ⟨ans,cut⟩⟩

theorem Input.computed_flow (g : G.Input b) (ne : s ≠ t)
    (yp : 0 < Y) (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    risk (fun u : Tape V b (confidence b b) =>
      let ps := G.partitions b u
      let (S,q,f) := G.solveWith ps s t b (2^56*b^7) Y
      G.computedCalls b u ∧ G.Approximates ps (qualityBound b (confidence b b)) ∧
        Separates s t S ∧ G.ApproxMax s t ε q f ∧ G.cut S ≤ (1+ε)*q) ≤ 1/2^b := by
  apply le_trans _ g.computed
  apply risk_mono
  rintro u ⟨ok,_,good,qual⟩
  have bp := g.pos
  have run := good.solveWith g.ratio ne (by positivity : 0 < 2^56*b^7)
    (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using qual) yp pos hi inv
  exact ⟨ok,good,run⟩

end GraphAlgorithms.Congestion.Network
