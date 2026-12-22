import Algorithms.Machine.Algebraic.Checked
import Algorithms.Matrix.Workspace.Fit

/-! Expose a stored result as a length-prefixed vector, using the cell before the page for the length. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def exportVec (p : Slot) (i : Page) : Workspace.Program :=
  .seq (.op (.alu .wordSub 0 ![saved 24 (slot i),saved 24 (33 : Slot)]))
    (.op (.store 0 (saved 24 p)))

theorem export_spec (h : Ready w a s) (len : get s p = .inl n) (v : Stored a s i x) :
    ∃ t, Exec w (exportVec p i) s t 2 ∧ slice 0 vectorEnc w (List.ofFn x) t := by
  have pos : 1 ≤ base a i := by unfold base; omega
  have := h.room i
  have := v.size
  have sub := exec_wordSub (s := s) (dst := 0) (a := saved 24 (slot i))
    (b := saved 24 (33 : Slot)) (i := base a i) (j := 1) (h.ptr i) h.one
    (by omega : base a i < 2^w) pos
  let q := base a i-1
  let d := s.set 0 (.inl q)
  have size : d.regs (saved 24 p) = .inl n :=
    (Function.update_of_ne (show saved 24 p ≠ 0 from (separate (0 : Reg) p).symm) _ _).trans len
  have write := Exec.store (k := w) (x := d) (addr := 0) (src := saved 24 p) (a := q)
    (by simp [real,model,address,d,Data.set,show q < 2^w by unfold q; omega])
    (by rw [size]; exact decide_eq_true (by omega : n < 2^w))
  refine ⟨_,sub.seq write,vectorResult (p := q) (x := x) rfl (by unfold q; omega) ?_ ?_⟩
  · exact (Function.update_self ..).trans size
  intro j
  rw [show q+1 = base a i by unfold q; omega]
  exact (Function.update_of_ne (by unfold q; omega : base a i+j.val ≠ q) _ _).trans (v.data j)

def wrap (body : Workspace.Program) (p : Slot) (i : Page) : Workspace.Program :=
  .seq load (.seq body (exportVec p i))

/-- The loader leaves the cells following the input pages available to the program. -/
theorem loaded_with_tail {tail : Cells} {body : Workspace.Program} {h B : ℕ} {args : ℕ → Cell} {data : ℕ → Cells}
    {α : Type} {enc : ValueEncoding real α} {result : α} {ret : Fin (24+64)}
    (pc : (.seq load body : Workspace.Program).size < 2^w) (room : 64+32*a < 2^w)
    (valid : ∀ j, 34 ≤ j → j < 64 → admissible w (args j) = true)
    (run : ∀ s, Ready w a s → get s = registers a args → OutputsSlice s.mem 64 (pages a h data) →
      OutputsSlice s.mem (64+h*a) tail → ∃ t, Clock.Checked w body s t b B ∧ slice ret enc w result t) :
    let input := State.initList (M := real) (r := 24+64) (.inl 0) (encode a h args data ++ tail)
    let program := Code.program (.seq load body) ret
    (∃ j, ExecutesSlice w program input (enc.encode result) j ∧ j ≤ b+130) ∧
    ∀ fuel, Clock.Space w program fuel input (B+129) := by
  obtain ⟨input,extra⟩ := splitCells
    (State.outputsSlice_initList (M := real) (r := 24+64) (.inl 0) (encode a h args data ++ tail) rfl)
  rw [Nat.zero_add,length] at extra
  obtain ⟨s,boot,ready,regs,stored,mem⟩ := load_preserves rfl input room valid
  obtain ⟨t,exec,out⟩ := run s ready regs stored (by rw [mem]; exact extra)
  have full : Clock.Checked w (.seq load body) _ t (b+129) (B+129) :=
    (exec.prepend boot.within).mono (by omega) (by omega)
  exact out.checked full pc

/-- Load the common header, run a checked block and return any encoded
slice. The return register and encoding are chosen by the caller. -/
theorem loaded_program {body : Workspace.Program} {h B : ℕ} {args : ℕ → Cell} {data : ℕ → Cells}
    {α : Type} {enc : ValueEncoding real α} {result : α} {ret : Fin (24+64)}
    (pc : (.seq load body : Workspace.Program).size < 2^w) (room : 64+32*a < 2^w)
    (valid : ∀ j, 34 ≤ j → j < 64 → admissible w (args j) = true)
    (run : ∀ s, Ready w a s → get s = registers a args → OutputsSlice s.mem 64 (pages a h data) →
      ∃ t, Clock.Checked w body s t b B ∧ slice ret enc w result t) :
    let input := State.initList (M := real) (r := 24+64) (.inl 0) (encode a h args data)
    let program := Code.program (.seq load body) ret
    (∃ j, ExecutesSlice w program input (enc.encode result) j ∧ j ≤ b+130) ∧
    ∀ fuel, Clock.Space w program fuel input (B+129) := by
  simpa only [List.append_nil] using loaded_with_tail (tail := []) (h := h) (data := data)
    (b := b) (B := B) (enc := enc) (result := result) (ret := ret) pc room valid
    (fun s ready regs stored _ => run s ready regs stored)

theorem wrap_spec {body : Workspace.Program} {h B : ℕ} {args : ℕ → Cell} {data : ℕ → Cells}
    (pc : (wrap body p i).size < 2^w) (room : 64+32*a < 2^w)
    (valid : ∀ j, 34 ≤ j → j < 64 → admissible w (args j) = true)
    (run : ∀ s, Ready w a s → get s = registers a args → OutputsSlice s.mem 64 (pages a h data) →
      ∃ t, Clock.Checked w body s t b B ∧ Ready w a t ∧ get t p = .inl n ∧ Stored a t i x) :
    let input := State.initList (M := real) (r := 24+64) (.inl 0) (encode a h args data)
    let program := (wrap body p i).program 0
    (∃ j, ExecutesSlice w program input (vectorEnc.encode (List.ofFn x)) j ∧ j ≤ b+132) ∧
    ∀ fuel, Clock.Space w program fuel input (B+131) := by
  apply loaded_program (body := .seq body (exportVec p i)) (b := b+2) (B := B+2)
    (enc := vectorEnc) (result := List.ofFn x) pc room valid
  intro s ready regs stored
  obtain ⟨t,exec,ht,len,out⟩ := run s ready regs stored
  obtain ⟨u,ret,res⟩ := export_spec ht len out
  exact ⟨u,exec.append ret,res⟩

end
end MatrixAlgorithms.Workspace
