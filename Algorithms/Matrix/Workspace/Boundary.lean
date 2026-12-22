import Algorithms.Matrix.Indexed.BoundaryProgram
import Algorithms.Matrix.Workspace.Output

/-! Compute all boundary weights into a reusable zero page. A trailing scratch cell absorbs contributions from missing labels. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

open Indexed.Boundary

def boundaries (i j k : Page) (p q r : Slot) : Program :=
  invokeWith [(1,33),(5,slot i),(6,slot k),(12,p),(14,slot j),(15,q),(16,r)] Indexed.Boundary.batch

theorem boundaries_spec {es : List (Edge m)} {ls : List (Fin m → Option (Fin n))}
    (h : Ready w a s) (ij : i < j) (jk : j < k)
    (start : Stored a s i (0 : Vec (n+1))) (src : Packed a s j (cells es))
    (keys : Packed a s k (ls.flatMap labels))
    (stop : get s p = .inl (base a j+(cells es).length))
    (endAt : get s q = .inl (base a k+(ls.flatMap labels).length))
    (stride : get s r = .inl (m+1)) :
    ∃ t, ExecWithin w (boundaries i j k p q r) s t (7+(ls.length*(es.length*22+6)+2)) ∧
      Stored a t i (output es ls) ∧ Changed a s t i := by
  let P (mem : ℕ → Cell) := ∀ v : Fin n, mem (base a i+v.val) = .inr (output es ls v)
  have := start.size
  suffices ∃ t, ExecWithin w (boundaries i j k p q r) s t (7+(ls.length*(es.length*22+6)+2)) ∧
      P t.mem ∧ Changed a s t i by
    obtain ⟨t,run,out,fr⟩ := this
    exact ⟨_,run,⟨by omega,out⟩,fr⟩
  unfold boundaries
  apply page_spec P h (by simp only [List.map_cons,List.map_nil]; decide)
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.ptr,h.one,stop,endAt,stride] at setup
  obtain ⟨one,baseAt,cur,edgeEnd,ptr,last,len,_⟩ := setup
  have := apart a ij
  have := apart a jk
  have := src.size
  have := keys.size
  have := h.room k
  have z : Totals d (base a i) (0 : Option (Fin n) → ℝ) := by
    intro v
    exact (congrFun mem _).trans (start.data ⟨key v,Nat.lt_succ_of_le (key_le v)⟩)
  have ctx : Context w (base a i) (base a j) (base a k+(ls.flatMap labels).length)
      (base a k) es (0 : Option (Fin n) → ℝ) d :=
    ⟨one,baseAt,cur,edgeEnd,ptr,last,len,by omega,z,by rw [mem]; exact src.data,by omega,by omega⟩
  obtain ⟨t,run,out,_,fr⟩ := batch_spec (ls := ls) ctx (by rw [mem]; exact keys.data) rfl
  exact ⟨_,run.within,fun v => out (some v),fun v hv => fr v (by omega)⟩

end
end MatrixAlgorithms.Workspace
