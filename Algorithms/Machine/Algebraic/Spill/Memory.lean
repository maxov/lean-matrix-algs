module
public import Algorithms.Machine.Algebraic.Spill.Code

/-! Translate indirect memory accesses by adding the memory base.
A successful source address check bounds every translated access. -/
public section
namespace RAMLib.Algebraic.Spill
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {r w v p : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) 6} {frame : ℕ → ℕ ⊕ K}

omit [Field K] [DecidableEq K] in
theorem address_eq {z : ℕ ⊕ K} {j : ℕ} (ok : address w z = some j) :
    z = .inl j ∧ j < 2^w := by
  cases z with
  | inl i =>
    simp [address] at ok
    rw [ok.2] at *
    exact ⟨rfl,ok.1⟩
  | inr => contradiction

namespace Holds
variable (h : Holds w v p frame x s)
include h

theorem read_mem {a : Fin r} (d : Fin r) {j : ℕ} (addr : address w (x.regs a) = some j)
    (ok : admissible w (x.mem j) = true) :
    ∃ t, Exec v (step (.load d a)) s t 8 ∧ Holds w v p frame (x.set d (x.mem j)) t := by
  obtain ⟨eq,lt⟩ := address_eq addr
  obtain ⟨u,fetch,h',ptr,_⟩ := h.fetch_slot (i := a) 3 (by decide)
    (by rw [eq]; exact decide_eq_true lt)
  have fit := (Nat.add_lt_add_left lt (p+r)).trans_le h.room
  have read := exec_loadAt (tmp := 2) (dst := 5) h'.memory (ptr.trans eq) fit
    (by rw [h'.data j lt]; exact wider h.wide ok)
  have ready := (h'.scratch (i := 2) (by decide) (.inl (p+r+j))).scratch (i := 5)
    (by decide) (u.mem (p+r+j))
  obtain ⟨t,write,out⟩ := ready.save_slot d (h'.data j lt) ok
  exact ⟨t,fetch.seq (read.seq write),out⟩

theorem write_mem {a i : Fin r} {j : ℕ} (addr : address w (x.regs a) = some j)
    (ok : admissible w (x.regs i) = true) :
    ∃ t, Exec v (step (.store a i)) s t 8 ∧ Holds w v p frame (x.write j (x.regs i)) t := by
  obtain ⟨eq,lt⟩ := address_eq addr
  obtain ⟨u,fetch,h',ptr,val⟩ := h.pair (a := a) (by rw [eq]; exact decide_eq_true lt) ok
  have fit := (Nat.add_lt_add_left lt (p+r)).trans_le h.room
  have write := exec_storeAt (src := 4) (tmp := 2) h'.memory (ptr.trans eq) fit (by decide)
    (by rw [val]; exact wider h.wide ok)
  rw [val] at write
  exact ⟨_,fetch.seq write,(h'.scratch (i := 2) (by decide) _).store lt _⟩

end Holds
end RAMLib.Algebraic.Spill
