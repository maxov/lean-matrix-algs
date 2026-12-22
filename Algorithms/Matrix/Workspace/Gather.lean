import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Matrix.Workspace.Output

/-! Gather from a resident vector and replace the index array by the resulting field entries. Repeated keys need no special handling. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def keys (f : Fin m → Fin n) : Cells := List.ofFn fun i => .inl (f i).val

theorem keys_valid (f : Fin m → Fin n) (fit : n < 2^w) : Record.Valid w (keys f) := by
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact decide_eq_true ((f i).isLt.trans fit)

def gather (p : Slot) (i j : Page) : Program :=
  invokeWith [(1,33),(2,p),(4,slot j),(5,slot i),(7,slot j)] Kernel.gather

theorem gather_spec {f : Fin m → Fin n} (h : Ready w a s) (ne : i ≠ j)
    (len : get s p = .inl m) (src : Stored a s i x) (idx : Packed a s j (keys f)) :
    ∃ t, ExecWithin w (gather p i j) s t (8+m*9) ∧
      Stored a t j (x ∘ f) ∧ Changed a s t j := by
  have size : m < a := by simpa [keys] using idx.size
  rw [show 8+m*9 = 5+(1+(m*9+2)) by omega]
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr,len] at setup
  obtain ⟨one,num,dest,source,atKeys,_⟩ := setup
  have := h.room i
  have := h.room j
  have := src.size
  have := separated a ne
  have ids : Indices d (base a j) f := by
    intro l
    rw [mem]
    simpa [keys] using idx.data l.val (by simp [keys])
  obtain ⟨e,run,_,out,_,rest⟩ := Kernel.gather_spec (w := w) (x := x)
    ⟨one,num⟩ dest source atKeys (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun l => (congrFun mem _).trans (src.data l)) ids
  exact ⟨e,run.within,out,rest⟩

/-- Read a key from a resident array and patch one vector entry.
Both the key and the scalar are read before any write. -/
def setAt (p q : Slot) (i j : Page) : Program :=
  invokeWith [(2,p),(4,slot j),(5,slot i),(6,q)]
    (.seq (loadAt 8 7 5 2) (storeAt 6 7 4 8))

theorem setAt_spec {f : Fin m → Fin n} {k : Fin m} {c : ℝ}
    (h : Ready w a s) (idx : Packed a s i (keys f)) (v : Stored a s j x)
    (offset : get s p = .inl k.val) (value : get s q = .inr c) :
    ∃ t, ExecWithin w (setAt p q i j) s t 8 ∧ Stored a t j (Function.update x (f k) c) ∧
      Changed a s t j := by
  apply write_spec (cost := 4) h (by simp only [List.map_cons,List.map_nil]; decide) v.size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.ptr,offset,value] at setup
  obtain ⟨off,dest,src,val⟩ := setup
  have size : m < a := by simpa [keys] using idx.size
  have := h.room i
  have := h.room j
  have := v.size
  have key : d.mem (base a i+k.val) = .inl (f k).val := by
    rw [mem]
    simpa [keys] using idx.data k.val (by simp [keys])
  have read := exec_loadWordAt (dst := 8) (tmp := 7) (w := w) src off (by omega) (by omega) key
  let e := (d.set 7 (.inl (base a i+k.val))).set 8 (.inl (f k).val)
  have write := exec_storeFieldAt (s := e) (w := w) (src := 6) (tmp := 7) (index := 8)
    (base := 4) (a := base a j) (i := (f k).val) (x := c) dest rfl (by omega) (by decide) val.1
  refine ⟨_,(read.seq write).within,?_,?_⟩
  · intro l
    by_cases eq : l = f k
    · subst l; simp [Data.write]
    rw [Function.update_of_ne eq]
    exact (Function.update_of_ne (by omega : base a j+l.val ≠ base a j+(f k).val) _ _).trans
      ((congrFun mem _).trans (v.data l))
  intro l hl
  exact Function.update_of_ne (by omega : l ≠ base a j+(f k).val) _ _

end
end MatrixAlgorithms.Workspace
