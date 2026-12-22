module
public import Algorithms.Machine.Algebraic.Spill.State
public import Algorithms.Machine.Algebraic.Array

/-! The compiler loads each operand from one spilled register and
writes the result through a checked address. -/
@[expose] public section
namespace RAMLib.Algebraic.Spill
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {r w v p : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) 6} {frame : ℕ → ℕ ⊕ K}

def fetch (d : Fin 6) (i : Fin r) : Code M 6 :=
  .seq (.op (.const 2 (.word i.val))) (loadAt d 2 0 2)

def save (i : Fin r) : Code M 6 :=
  .seq (.op (.const 2 (.word i.val))) (storeAt 5 2 0 2)

namespace Holds
variable (h : Holds w v p frame x s)
include h

theorem slot_fit (i : Fin r) : p+i.val < 2^v :=
  (Nat.add_lt_add_left i.isLt p).trans_le ((Nat.le_add_right ..).trans h.room)

theorem fetch_slot {i : Fin r} (d : Fin 6) (hi : 3 ≤ d.val)
    (ok : admissible w (x.regs i) = true) :
    ∃ t, Exec v (fetch d i) s t 3 ∧ Holds w v p frame x t ∧ t.regs d = x.regs i ∧
      ∀ j : Fin 6, 3 ≤ j.val → j ≠ d → t.regs j = s.regs j := by
  have room := h.slot_fit i
  have a := exec_word (s := s) (dst := 2) (by omega : i.val < 2^v)
  have b := exec_loadAt (x := s.set 2 (.inl i.val)) (base := 0) (index := 2) (dst := d)
    (tmp := 2) (a := p) (i := i.val) h.regs rfl (by omega : p+i.val < 2^v)
    (by change admissible v (s.mem _) = true; rw [h.slots]; exact wider h.wide ok)
  refine ⟨_,a.seq b,((h.scratch (i := 2) (by decide) _).scratch (i := 2) (by decide) _).scratch
    (i := d) (by omega) _,?_,?_⟩
  · simp [Data.set,h.slots]
  intro j hj ne
  simp [Data.set,ne,show j ≠ 2 by omega]

theorem save_slot (i : Fin r) {a : ℕ ⊕ K} (eq : s.regs 5 = a)
    (ok : admissible w a = true) :
    ∃ t, Exec v (save i) s t 3 ∧ Holds w v p frame (x.set i a) t := by
  have room := h.slot_fit i
  have first := exec_word (s := s) (dst := 2) (by omega : i.val < 2^v)
  have last := exec_storeAt (x := s.set 2 (.inl i.val)) (base := 0) (index := 2) (src := 5)
    (tmp := 2) (a := p) (i := i.val) h.regs rfl (by omega : p+i.val < 2^v) (by decide)
    (by change admissible v (s.regs 5) = true; rw [eq]; exact wider h.wide ok)
  subst a
  exact ⟨_,first.seq last,((h.scratch (i := 2) (by decide) _).scratch (i := 2)
    (by decide) _).put i _⟩

theorem pair {a b : Fin r} (ha : admissible w (x.regs a) = true)
    (hb : admissible w (x.regs b) = true) :
    ∃ t, Exec v (.seq (fetch 3 a) (fetch 4 b)) s t 6 ∧ Holds w v p frame x t ∧
      t.regs 3 = x.regs a ∧ t.regs 4 = x.regs b := by
  obtain ⟨u,one,h',left,_⟩ := h.fetch_slot 3 (by decide) ha
  obtain ⟨t,two,h'',right,keep⟩ := h'.fetch_slot 4 (by decide) hb
  exact ⟨t,one.seq two,h'',(keep 3 (by decide) (by decide)).trans left,right⟩

end Holds
end RAMLib.Algebraic.Spill
