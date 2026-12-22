import Algorithms.Matrix.Workspace.Scalar

/-! Sum the results of a parameterized pointwise operation directly, without materializing the intermediate vector. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def reducePairs (p q r : Slot) (i j : Page) (op : Block) (dest : Slot) : Program :=
  scalar [(1,33),(2,p),(4,slot i),(5,slot j),(7,q),(12,r)]
    (Kernel.reduce (.seq (pair 4) op)) 11 dest

theorem reducePairs_spec {op : Block} {c d : ℕ ⊕ ℝ} {f : ℝ → ℝ → ℝ}
    (opOk : PairOp op c d f b) (h : Ready w a s) (len : get s p = .inl n)
    (lhs : Stored a s i x) (rhs : Stored a s j y) (C : get s q = c) (D' : get s r = d)
    (dest : Slot) :
    ∃ u, ExecWithin w (reducePairs p q r i j op dest) s (put u dest (∑ l, f (x l) (y l)))
      (6+(1+(1+(n*(4+b+4)+2)))+1) ∧ get u = get s ∧ u.mem = s.mem := by
  apply scalar_spec h dest (by simp only [List.map_cons,List.map_nil]; decide) (fun mem => mem = s.mem)
  intro u mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr] at setup
  obtain ⟨one,num,left,right,first,second,_⟩ := setup
  have := lhs.size
  have := h.room i
  have := h.room j
  obtain ⟨e,run,out,_,same⟩ := reduceWith_spec (w := w) (x := x) (y := y) (f := f)
    (b := b) (op := op) (fun l u v keep => opOk.2 l u v ((keep 7 (by decide)).trans (first.trans C))
      ((keep 12 (by decide)).trans (second.trans D')))
    ⟨one,num.trans len⟩ left right (by omega) (by omega) (by omega)
    (fun z => (congrFun mem _).trans (lhs.data z)) (fun z => (congrFun mem _).trans (rhs.data z))
  exact ⟨e,run,out,same.trans mem⟩

end
end MatrixAlgorithms.Workspace
