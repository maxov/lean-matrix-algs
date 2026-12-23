import Applications.Cut.Uniform.Score.Theory.Basic
import Algorithms.Graph.Cut.Call

namespace UniformCut.RAM
open GraphAlgorithms Sides MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m : ℕ} (G : GraphAlgorithms.Graph n m) (S : Side ℝ (List.finRange n))

def quantities :=
  (cost (List.finRange m) G.weight G.src G.dst S.val,
   bal ℝ (List.finRange n) S.val,
   value (List.finRange n) (List.finRange m) G.weight G.src G.dst S)

abbrev quantitiesEnc : ValueEncoding real (ℝ × ℝ × ℝ) :=
  encProd encReal (encProd encReal encReal)

/-- This call starts with the membership vector. The separate list
program also pays to construct it. -/
theorem evaluate_spec {s : D} {p w : ℕ} (wide : 6 ≤ w)
    (stored : OutputsSlice s.mem 0 (Cut.membership G S.val.toFinset).cells)
    (ptr : s.regs 11 = .inl p)
    (sep : (Cut.membership G S.val.toFinset).cells.length ≤ p) (room : p+3 ≤ 2^w) :
    ∃ t, ExecWithin w Cut.scoreAt s t (17*m+6*n+30) ∧
      OutputsSlice t.mem 0 (Cut.membership G S.val.toFinset).cells ∧
      slice 11 quantitiesEnc w (quantities G S) t ∧ Kernel.Outside s t p 3 := by
  rw [quantities,cost_eq,bal_eq _ S.property.1,value_eq]
  exact Cut.evaluate_keep G S.val.toFinset wide stored ptr sep room

/-- Frontier computes all three quantities on an edge list with a supplied membership
vector. The list order in the mathematical objective has no effect on the program. -/
theorem evaluate_work : Cslib.GenericRAM.Algebraic.RealComputableInO
    (fun a : Cut.Instance =>
      (cost (List.finRange a.m) a.graph.weight a.graph.src a.graph.dst a.side.toList,
       bal ℝ (List.finRange a.n) a.side.toList,
       value (List.finRange a.n) (List.finRange a.m) a.graph.weight a.graph.src a.graph.dst
         (side a.side a.valid))) (· + 1) Cut.scoreSize := by
  refine RAMLib.Algebraic.view Cut.score_work id (fun _ => rfl) ?_
  intro a
  rw [cost_eq, bal_eq _ a.side.nodup_toList, value_eq, side_toFinset, Finset.toList_toFinset]
  rfl

end
end UniformCut.RAM
