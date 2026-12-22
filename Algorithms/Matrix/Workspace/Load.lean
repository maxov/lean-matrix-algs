import Algorithms.Machine.Record.Basic
import Algorithms.Matrix.Workspace.Memory

/-! Load a header of page addresses, dimensions and field parameters. Only input pages have to be supplied. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

abbrev Cell := ℕ ⊕ ℝ

def registers (a : ℕ) (args : ℕ → Cell) (j : Slot) : Cell :=
  if j.val < 32 then .inl (64+j.val*a)
  else if j.val = 32 then .inl 0
  else if j.val = 33 then .inl 1 else args j.val

def pages (a h : ℕ) (data : ℕ → Cells) : Cells :=
  List.ofFn (fun j : Fin (h*a) => ((data (j.val/a))[j.val%a]?).getD (.inl 0))

def encode (a h : ℕ) (args : ℕ → Cell) (data : ℕ → Cells) :=
  List.ofFn (registers a args) ++ pages a h data

def load : Workspace.Program :=
  .seq (.op (.const 1 (.word 1))) (Record.read 0 1 (List.ofFn (saved 24 (n := 64))))

variable {h : ℕ} {args : ℕ → Cell} {data : ℕ → Cells}

theorem length : (encode a h args data).length = 64+h*a := by simp only [encode,pages,List.length_append,List.length_ofFn]

theorem register_valid (room : 64+32*a < 2^w)
    (valid : ∀ j, 34 ≤ j → j < 64 → admissible w (args j) = true) (l : Slot) :
    admissible w (registers a args l) = true := by
  unfold registers
  split
  next lt =>
    have := Nat.mul_le_mul_right a lt.le
    exact decide_eq_true (by omega : 64+l.val*a < 2^w)
  split
  · exact decide_eq_true (by omega : 0 < 2^w)
  split
  · exact decide_eq_true (by omega : 1 < 2^w)
  exact valid l.val (by omega) l.isLt

theorem of_pages (stored : OutputsSlice s.mem 64 (pages a h data))
    (lt : i.val < h) (size : (data i.val).length < a) : Packed a s i (data i.val) := by
  refine ⟨size,?_⟩
  intro j hj
  have : i.val*a+j < h*a := by
    have le := Nat.mul_le_mul_right a lt
    rw [Nat.succ_mul] at le; omega
  have pos : 0 < a := by omega
  have div : (i.val*a+j)/a = i.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (by omega),zero_add]
  have mod : (i.val*a+j)%a = j := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have read := stored (i.val*a+j) (by simpa [pages])
  simpa [pages,base,div,mod,List.getElem?_eq_getElem hj,Nat.add_assoc] using read


theorem Ready.of_registers (eq : get t = registers a args) (room : 64+32*a < 2^w)
    (valid : ∀ j, 34 ≤ j → j < 64 → admissible w (args j) = true) : Ready w a t := by
  have ok := register_valid room valid
  refine ⟨?_,?_,?_,?_,room⟩
  · intro j
    change admissible w (get t j) = true
    rw [eq]; exact ok j
  · intro i
    rw [eq,registers,ite_eq_left (show (slot i).val < 32 from i.isLt)]
    rfl
  · rw [eq]; rfl
  · rw [eq]; rfl

theorem load_preserves (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (encode a h args data)) (room : 64+32*a < 2^w)
    (valid : ∀ j, 34 ≤ j → j < 64 → admissible w (args j) = true) :
    ∃ t, Exec w load s t 129 ∧ Ready w a t ∧ get t = registers a args ∧
      OutputsSlice t.mem 64 (pages a h data) ∧ t.mem = s.mem := by
  let is := List.ofFn (saved 24 (n := 64))
  let d := s.set 1 (.inl 1)
  obtain ⟨src,rest⟩ := Record.unpack (s := d) (p := 0) (args := List.ofFn (registers a args))
    (tail := pages a h data) input
  have len : is.length = 64 := List.length_ofFn
  have ok := register_valid room valid
  obtain ⟨t,run,_,vals,_,mem⟩ := Record.read_spec (s := d) (ptr := 0) (one := 1) (p := 0)
    is zero rfl (by decide) (by unfold is; decide) (by unfold is; decide)
    (by unfold is; decide) (by omega : 0+is.length < 2^w)
    (by rw [len,List.length_ofFn]) src (by
      intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact ok i)
  rw [len] at run
  rw [List.length_ofFn] at rest
  have eq : get t = registers a args := by
    unfold is at vals
    rw [List.map_ofFn] at vals
    exact List.ofFn_injective vals
  refine ⟨t,(exec_word (by omega : 1 < 2^w)).seq run,Ready.of_registers eq room valid,eq,(by rw [mem]; exact rest),mem⟩

theorem load_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (encode a h args data)) (room : 64+32*a < 2^w)
    (valid : ∀ j, 34 ≤ j → j < 64 → admissible w (args j) = true) :
    ∃ t, Exec w load s t 129 ∧ Ready w a t ∧ get t = registers a args ∧
      OutputsSlice t.mem 64 (pages a h data) := by
  obtain ⟨t,run,h,regs,stored,_⟩ := load_preserves zero input room valid
  exact ⟨t,run,h,regs,stored⟩

def fields (x : Vec n) : Cells := List.ofFn (fun i => .inr (x i))

theorem stored_fields (h : Packed a s i (fields x)) : Stored a s i x :=
  ⟨by simpa only [fields,List.length_ofFn] using h.size,
    fun j => by simpa [fields] using h.data j.val (by simp [fields])⟩

end
end MatrixAlgorithms.Workspace
