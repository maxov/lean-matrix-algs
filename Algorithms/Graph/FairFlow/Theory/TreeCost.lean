import Algorithms.Graph.FairFlow.Theory.Tree

/-! Indexed updates for of the reverse discovery pass. One arc
writes a single flow entry and two vertex balances. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  [DecidableEq E] (G : Network V E)

def gatherStep (a : E × Bool) (f : E → ℝ) (u : V → ℝ) :=
  let x := G.child a
  let y := G.parent a
  let q := u x
  let v := Function.update u x 0
  (Function.update f a.1 (f a.1 + if a.2 then -q else q),Function.update v y (v y + q))

omit [Fintype E] [Fintype V] in
theorem gatherStep_eq (a : E × Bool) (f : E → ℝ) (u : V → ℝ) :
    G.gatherStep a f u =
    (f + pushEdge a (u (G.child a)),u - pair (G.child a) (G.parent a) (u (G.child a))) := by
  apply Prod.ext
  · funext i
    by_cases e : i = a.1 <;> simp [gatherStep,Function.update_apply,pushEdge,e]
  funext v
  by_cases e : v = G.parent a <;> by_cases h : v = G.child a
  · simp [gatherStep,pair,← e,← h]
  · simp [gatherStep,pair,← e,h,Ne.symm h]
  · simp [gatherStep,pair,← h,e,Ne.symm e]
  simp [gatherStep,Function.update_apply,pair,e,h,Ne.symm e,Ne.symm h]

def gatherScan (d : V → ℝ) (xs : List (E × Bool)) :=
  xs.foldr (fun a z => (G.gatherStep a z.1.1 z.1.2,z.2+1))
    (((0 : E → ℝ),d),(0 : ℕ))

omit [Fintype E] [Fintype V] in
theorem gatherScan_eq (d : V → ℝ) (xs : List (E × Bool)) :
    G.gatherScan d xs = (G.gather d xs,xs.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold gatherScan at *
    rw [List.foldr_cons,ih,gather]
    simp [gatherStep_eq]

theorem treeRoute_scan (d : V → ℝ) :
    (G.gatherScan d G.spanning).1.1 = G.treeRoute d ∧
      (G.gatherScan d G.spanning).2 ≤ Fintype.card V := by
  rw [gatherScan_eq]
  exact ⟨rfl,by simpa using G.spanning_spec.length⟩

end GraphAlgorithms.Congestion.Network
