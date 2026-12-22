import Algorithms.Matrix.Indexed.BoundaryProgram
import Algorithms.Matrix.Workspace.Output

/-! Compute all boundary weights into a reusable zero page. A trailing scratch cell absorbs contributions from missing labels. Both sources must follow the accumulator and may appear in either order. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

open Indexed.Boundary

def boundaries (i j k : Page) (p q r : Slot) : Program :=
  invokeWith [(1,33),(5,slot i),(6,slot k),(12,p),(14,slot j),(15,q),(16,r)] Indexed.Boundary.batch

theorem boundaries_spec {es : List (Edge m)} {ls : List (Fin m → Option (Fin n))}
    (h : Ready w a s) (ij : i < j) (ik : i < k)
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
  have := apart a ik
  have := h.room j
  have := src.size
  have := keys.size
  have := h.room k
  have z : Totals d (base a i) (0 : Option (Fin n) → ℝ) := by
    intro v
    exact (congrFun mem _).trans (start.data ⟨key v,Nat.lt_succ_of_le (key_le v)⟩)
  have ctx : Context w (base a i) (base a j) (base a k+(ls.flatMap labels).length)
      (base a k) es (0 : Option (Fin n) → ℝ) d :=
    ⟨one,baseAt,cur,edgeEnd,ptr,last,len,by omega,z,by rw [mem]; exact src.data,by omega,by omega,by omega⟩
  obtain ⟨t,run,out,_,fr⟩ := batch_spec (ls := ls) ctx (by rw [mem]; exact keys.data) rfl
  exact ⟨_,run.within,fun v => out (some v),fun v hv => fr v (by omega)⟩

/-- Clear all row totals and the extra cell used by missing owners. -/
def clearTotals (i : Page) (rows zero : Slot) : Program :=
  invokeWith [(1,33),(2,rows),(4,slot i),(8,zero)]
    (.seq (.op (.alu .wordAdd 2 ![2,1])) (alloc 4 2 3 1 8))

theorem clearTotals_spec {rows zero : Slot} (h : Ready w a s)
    (len : get s rows = .inl n) (value : get s zero = .inr 0) (size : n+1 < a) (i : Page) :
    ∃ t, ExecWithin w (clearTotals i rows zero) s t (4+(1+(4*(n+1)+3))) ∧
      Stored a t i (0 : Vec (n+1)) ∧ Changed a s t i := by
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) size
  intro d _ setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr] at setup
  obtain ⟨one,num,dest,v,_⟩ := setup
  have := h.room i
  have succ := exec_wordAdd (dst := 2) (num.trans len) one (by omega : n+1 < 2^w)
  obtain ⟨e,run,_,_,_,out,fr⟩ := alloc_spec (s := d.set 2 (.inl (n+1)))
    (ptr := 4) (len := 2) (limit := 3) (one := 1) (value := 8) (base := base a i) (n := n+1)
    (v := .inr 0) dest rfl one (v.trans value) (by omega : base a i+(n+1) < 2^w)
    rfl (by decide) (by decide) (by decide)
  exact ⟨e,(succ.seq run).within,fun j => out _ j.isLt,fun j hj => fr.mem j (by simp; omega)⟩

def freshBoundaries (i j k : Page) (p q r rows zero : Slot) : Program :=
  .seq (clearTotals i rows zero) (boundaries i j k p q r)

theorem freshBoundaries_spec {es : List (Edge m)} {ls : List (Fin m → Option (Fin n))}
    {rows zero : Slot} (h : Ready w a s) (ij : i < j) (ik : i < k)
    (len : get s rows = .inl n) (value : get s zero = .inr 0) (size : n+1 < a)
    (src : Packed a s j (cells es)) (keys : Packed a s k (ls.flatMap labels))
    (stop : get s p = .inl (base a j+(cells es).length))
    (endAt : get s q = .inl (base a k+(ls.flatMap labels).length))
    (stride : get s r = .inl (m+1)) :
    ∃ t, ExecWithin w (freshBoundaries i j k p q r rows zero) s t
      ((4*(n+1)+8)+(7+(ls.length*(es.length*22+6)+2))) ∧
      Stored a t i (output es ls) ∧ Changed a s t i := by
  obtain ⟨u,clear,start,e⟩ := clearTotals_spec h len value size i
  obtain ⟨t,go,out,f⟩ := boundaries_spec (e.ready h) ij ik start (e.packed src ij.ne')
    (e.packed keys ik.ne') ((congrFun e.regs _).trans stop)
    ((congrFun e.regs _).trans endAt) ((congrFun e.regs _).trans stride)
  exact ⟨t,(clear.seq go).mono (by omega),out,e.trans f⟩

end
end MatrixAlgorithms.Workspace
