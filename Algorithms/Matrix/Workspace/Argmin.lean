import Algorithms.Matrix.Vector.Argmin
import Algorithms.Matrix.Workspace.Batch

/-! One-hot mask of the first minimum. Read all costs before clearing the destination, so input and output may coincide. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def minMask (p q r : Slot) (i j : Page) : Program :=
  invokeWith [(1,33),(2,p),(4,slot i),(5,slot j),(12,slot j),(7,q),(13,r)]
    (.seq Kernel.argmin (.seq (alloc 5 2 6 1 7) (storeAt 13 10 12 8)))

theorem minMask_spec (h : Ready w a s) (len : get s p = .inl n)
    (zero : get s q = .inr 0) (one : get s r = .inr 1) (v : Stored a s i x)
    (pos : 0 < n) (j : Page) :
    ∃ t, ExecWithin w (minMask p q r i j) s t (17+13*n) ∧
      Stored a t j (Order.spike (Order.firstMin x pos)) ∧ Changed a s t j := by
  rw [show 17+13*n = 7+((9*n+5)+((4*n+3)+2)) by omega]
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) v.size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr] at setup
  obtain ⟨inc,num,src,dest,ptr,z,o,_⟩ := setup
  have := h.room i
  have := h.room j
  have := v.size
  obtain ⟨e,read,best⟩ := argmin_spec (x := x) ⟨inc,num.trans len⟩ src
    (by omega : n < 2^w) (by omega) (fun l => (congrFun mem _).trans (v.data l)) pos
  have f := Frame.scratch read.within {3,8,9,10,11} (by decide)
  obtain ⟨t,clear,_,_,_,out,g⟩ := alloc_spec (limit := 6)
    ((f.reg _ (by decide)).trans dest) ((f.reg _ (by decide)).trans (num.trans len))
    ((f.reg _ (by decide)).trans inc) ((f.reg _ (by decide)).trans (z.trans zero))
    (by omega : base a j+n < 2^w) rfl (by decide) (by decide) (by decide)
  let m := Order.firstMin x pos
  have write := exec_storeFieldAt (tmp := 10)
    ((g.reg _ (by decide)).trans ((f.reg _ (by decide)).trans ptr))
    ((g.reg _ (by decide)).trans best)
    (by omega : base a j+m.val < 2^w) (by decide : (13:Reg) ≠ 10)
    ((g.reg _ (by decide)).trans ((f.reg _ (by decide)).trans (o.trans one)))
  refine ⟨_,read.within.seq (clear.within.seq write.within),?_,?_⟩
  · intro l
    by_cases eq : l = m
    · subst l; simp [Data.write,Order.spike,m]
    rw [Order.spike,ite_eq_right eq]
    exact (Function.update_of_ne (by omega : base a j+l.val ≠ base a j+m.val) _ _).trans
      (out _ l.isLt)
  intro k hk
  exact (Function.update_of_ne (by omega : k ≠ base a j+m.val) _ _).trans
    ((g.mem _ (by simp; omega)).trans (congrFun f.mem_eq _))

end
end MatrixAlgorithms.Workspace
