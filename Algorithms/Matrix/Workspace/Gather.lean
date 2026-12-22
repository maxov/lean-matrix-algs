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

def setArgs (p q : Slot) (i j : Page) : List (Reg × Slot) :=
  [(2,p),(4,slot j),(5,slot i),(6,q)]

/-- Read a key from a resident array and patch one cell.
Both the key and the value are read before any write. -/
def setAt (p q : Slot) (i j : Page) : Program :=
  invokeWith (setArgs p q i j)
    (.seq (loadAt 8 7 5 2) (storeAt 6 7 4 8))

theorem setAt_mem {f : Fin m → Fin n} {k : Fin m}
    (h : Ready w a s) (idx : Packed a s i (keys f)) (size : n < a)
    (offset : get s p = .inl k.val) (j : Page) (q : Slot) :
    ∃ t, ExecWithin w (setAt p q i j) s t 8 ∧ Changed a s t j ∧
      t.mem = Function.update s.mem (base a j+(f k).val) (get s q) := by
  have := h.room j
  obtain ⟨t,run,regs,mem⟩ := invokeWith_spec (r := 24)
    (P := fun e => e.mem = Function.update s.mem (base a j+(f k).val) (get s q))
    (args := setArgs p q i j)
    (body := .seq (loadAt 8 7 5 2) (storeAt 6 7 4 8)) (cost := 4) h.valid
    (by simp only [setArgs,List.map_cons,List.map_nil]; decide) (by
      intro d mem setup
      let args := setArgs p q i j
      change args.map (fun z => d.regs z.1) = args.map (fun z => get s z.2) at setup
      simp only [args,setArgs,List.map_cons,List.map_nil,List.cons.injEq,h.ptr,offset] at setup
      obtain ⟨off,dest,src,val⟩ := setup
      have keySize : m < a := by simpa [keys] using idx.size
      have := h.room i
      have := h.room j
      have key : d.mem (base a i+k.val) = .inl (f k).val := by
        rw [mem]
        simpa [keys] using idx.data k.val (by simp [keys])
      have read := exec_loadWordAt (dst := 8) (tmp := 7) (w := w) src off (by omega) (by omega) key
      let e := (d.set 7 (.inl (base a i+k.val))).set 8 (.inl (f k).val)
      have valid : admissible w (e.regs 6) = true := by
        change admissible w (d.regs 6) = true
        rw [val.1]; exact h.valid q
      have write := exec_storeAt (x := e) (w := w) (src := 6) (tmp := 7) (index := 8)
        (base := 4) (a := base a j) (i := (f k).val) dest rfl (by omega) (by decide) valid
      refine ⟨_,(read.seq write).within,?_⟩
      change Function.update d.mem _ (d.regs 6) = _
      rw [mem,val.1])
  change t.mem = _ at mem
  refine ⟨t,run,⟨regs,?_⟩,mem⟩
  intro l hl
  rw [mem,Function.update_of_ne (by omega : l ≠ base a j+(f k).val)]

theorem setAt_packed {f : Fin m → Fin n} {k : Fin m}
    (h : Ready w a s) (idx : Packed a s i (keys f)) (v : Packed a s j l)
    (len : n ≤ l.length) (offset : get s p = .inl k.val) (q : Slot) :
    ∃ t, ExecWithin w (setAt p q i j) s t 8 ∧
      Packed a t j (l.set (f k).val (get s q)) ∧ Changed a s t j := by
  obtain ⟨t,run,frame,mem⟩ := setAt_mem h idx (len.trans_lt v.size) offset j q
  refine ⟨t,run,⟨by simpa using v.size,?_⟩,frame⟩
  intro b hb
  rw [mem,List.getElem_set]
  split
  next eq => subst b; exact Function.update_self ..
  next ne =>
    rw [Function.update_of_ne (by omega : base a j+b ≠ base a j+(f k).val)]
    exact v.data b (by simpa using hb)

theorem setAt_spec {f : Fin m → Fin n} {k : Fin m} {c : ℝ}
    (h : Ready w a s) (idx : Packed a s i (keys f)) (v : Stored a s j x)
    (offset : get s p = .inl k.val) (value : get s q = .inr c) :
    ∃ t, ExecWithin w (setAt p q i j) s t 8 ∧ Stored a t j (Function.update x (f k) c) ∧
      Changed a s t j := by
  obtain ⟨t,run,frame,mem⟩ := setAt_mem h idx v.size offset j q
  refine ⟨t,run,⟨v.size,?_⟩,frame⟩
  intro l
  rw [mem,value]
  by_cases eq : l = f k
  · subst l; simp
  rw [Function.update_of_ne eq,Function.update_of_ne (by omega : base a j+l.val ≠ base a j+(f k).val)]
  exact v.data l

end
end MatrixAlgorithms.Workspace
