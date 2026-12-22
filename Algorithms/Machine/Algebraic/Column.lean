module
public import Algorithms.Machine.Algebraic.Array
public import Algorithms.Machine.Memory.Frame

/-! Tables indexed by arbitrary payloads. The address map can include
padding or a stride for interleaved records. Local writes require
injectivity only for the column being updated. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w : ℕ} {s t : Data (model K less) r} {ptr src dst : Fin r}
    {α β : Type*} {loc : α → ℕ} {enc : β → ℕ ⊕ K} {data : α → β} {x : α} {v : β}

def Column (s : Data (model K less) r) (loc : α → ℕ) (enc : β → ℕ ⊕ K)
    (data : α → β) := ∀ i, s.mem (loc i) = enc (data i)

namespace Column

theorem keep (h : Column s loc enc data)
    (mem : ∀ i, t.mem (loc i) = s.mem (loc i)) : Column t loc enc data :=
  fun i => (mem i).trans (h i)

theorem frame {R : Set (Fin r)} {W : Set ℕ} (h : Column s loc enc data)
    (fr : Frame (M := model K less) R W s t) (sep : ∀ i, loc i ∉ W) :
    Column t loc enc data := h.keep (fun i => fr.mem _ (sep i))

theorem read (h : Column s loc enc data) (p : s.regs ptr = .inl (loc x))
    (fit : loc x < 2^w) (valid : admissible w (enc (data x)) = true) :
    Exec w (.op (.load dst ptr)) s (s.set dst (enc (data x))) 1 :=
  exec_read p (h x) fit valid

theorem update [DecidableEq α] (h : Column s loc enc data) (inj : Function.Injective loc)
    (cell : t.mem (loc x) = enc v)
    (mem : ∀ j, j ≠ loc x → t.mem j = s.mem j) :
    Column t loc enc (Function.update data x v) := by
  intro i
  by_cases eq : i = x
  · subst i; simpa using cell
  rw [mem _ (inj.ne eq),Function.update_of_ne eq,h]

theorem store [DecidableEq α] (h : Column s loc enc data) (inj : Function.Injective loc)
    (addr : s.regs ptr = .inl (loc x)) (value : s.regs src = enc v)
    (fit : loc x < 2^w) (valid : admissible w (enc v) = true) :
    ∃ t, Exec w (.op (.store ptr src)) s t 1 ∧ Column t loc enc (Function.update data x v) ∧
      Frame (M := model K less) ∅ {loc x} s t := by
  have run := Exec.store (M := model K less) (k := w) (x := s) (addr := ptr) (src := src)
    (a := loc x) (by simp [model,address,addr,fit]) (by rw [value]; exact valid)
  refine ⟨_,run,h.update inj ?_ (fun j hj => Function.update_of_ne hj _ _),Frame.write ..⟩
  simp [Data.write,value]

end Column
end RAMLib.Algebraic
