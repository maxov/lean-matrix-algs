module
public import Algorithms.Machine.Randomness.Online.Weighted.Cell

/-! Linear lookup on a prepared cumulative distribution, including ties
from zero weights. The search returns the first strictly larger mass. -/
@[expose] public section
namespace RAMLib.Online.Weighted
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Flat Random
noncomputable section

variable {s : Source} {x y z : Data 24} {d p D : ℕ} {w : Fin d → ℝ}

structure Input (s : Source) (p : ℕ) (w : Fin d → ℝ) (x : Data 24) : Prop where
  nn : ∀ i, 0 ≤ w i
  pos : 0 < ∑ i, w i
  one : x.regs 1 = .inl 1
  size : x.regs 2 = .inl d
  radix : x.regs 5 = .inl (2^s.bits)
  ptr : x.regs 6 = .inl p
  total : x.regs 7 = .inr (∑ i, w i)
  cdf : ∀ i : Fin d, x.mem (p+i.val) = .inr (cumulative w (i.val+1))
  fit : p+d < 2^s.width

abbrev Scratch (x y : Data 24) := Frame {8,9,10,11,12,13,14,17} ∅ x y

theorem draw_frame (x : Data 24) (a : s.Digit) : Scratch x (x.set 17 (.inl a.val)) := by
  refine ⟨fun i hi => ?_,fun _ _ => rfl⟩
  have ne : i ≠ 17 := by intro e; subst i; exact hi (by decide)
  simp [GenericRAM.Data.set,ne]

namespace Input
variable (h : Input s p w x)

def law (h : Input s p w x) := weighted w h.nn h.pos

theorem keep (h : Input s p w x) (fr : Scratch x y) : Input s p w y :=
  ⟨h.nn,h.pos,(fr.reg 1 (by decide)).trans h.one,(fr.reg 2 (by decide)).trans h.size,
   (fr.reg 5 (by decide)).trans h.radix,(fr.reg 6 (by decide)).trans h.ptr,
   (fr.reg 7 (by decide)).trans h.total,
   fun i => (congrFun fr.mem_eq _).trans (h.cdf i),h.fit⟩

theorem mass (j : Fin D) :
    cumulative w (h.law.draw j).val ≤ point j * ∑ i, w i ∧
    point j * (∑ i, w i) < cumulative w ((h.law.draw j).val+1) := by
  have holds := (h.law.correct ⟨_,unit j⟩ (h.law.draw j)).mp rfl
  exact ⟨(div_le_iff₀ h.pos).mp holds.1,(lt_div_iff₀ h.pos).mp holds.2⟩

theorem order (j : Fin D) (i : Fin d) :
    point j * (∑ i, w i) < cumulative w (i.val+1) ↔ (h.law.draw j).val ≤ i.val := by
  constructor
  · exact fun lt => le_of_not_gt fun gt =>
      lt.not_ge ((cumulative_mono h.nn gt).trans (h.mass j).1)
  · exact fun le => (h.mass j).2.trans_le (cumulative_mono h.nn (Nat.succ_le_succ le))
end Input

structure Found (h : Input s p w x) (j : Fin D) (y : Data 24) : Prop where
  frame : Scratch x y
  low : y.regs 10 = .inr (point j)
  high : y.regs 11 = .inr (edge j)
  idx : y.regs 8 = .inl (h.law.draw j).val

def linear : CPU 24 :=
  .seq (.op (.alu .mul 13 ![10,7])) <| .seq (.op (.const 8 (.word 0))) Linear.seek

theorem linear_spec (h : Input s p w x) (j : Fin D) (fr : Scratch x y)
    (low : y.regs 10 = .inr (point j)) (high : y.regs 11 = .inr (edge j)) :
    ∃ z, GenericRAM.ExecWithin s.width linear y z (7*d+12) ∧ Found h j z := by
  have hy := h.keep fr
  let u := (y.set 13 (.inr (point j * ∑ i, w i))).set 8 (.inl 0)
  obtain ⟨z,search,idx,_⟩ := Linear.seek_spec (s := u) (lo := 0)
    (v := fun i : Fin d => cumulative w (i.val+1)) (x := point j * ∑ i, w i)
    hy.one hy.size hy.ptr hy.cdf rfl rfl h.fit (Nat.zero_le _) (h.law.draw j).isLt (h.order j)
  have run : GenericRAM.ExecWithin s.width linear y z (7*d+12) := by
    have le := (h.law.draw j).isLt
    rw [show 7*d+12 = 1+(1+(7*d+10)) by omega]
    exact (exec_mul low hy.total).within.seq ((exec_word (Nat.two_pow_pos _)).within.seq
      (search.mono (by omega)))
  exact ⟨z,run,fr.trans (Frame.scratch run _ (by decide)),
    (Frame.saved run 10 (by decide)).trans low,
    (Frame.saved run 11 (by decide)).trans high,idx⟩

def first : CPU 24 := .seq endpoints linear
def again : CPU 24 := .seq splitCell linear

theorem first_spec (h : Input s p w x) (a : s.Digit) :
    ∃ y, GenericRAM.ExecWithin s.width first (x.set 17 (.inl a.val)) y (7*d+18) ∧ Found h a y := by
  obtain ⟨y,run,l,u⟩ := endpoints_spec (x := x.set 17 (.inl a.val)) a h.one h.radix rfl
  obtain ⟨z,search,ok⟩ := linear_spec h a
    ((draw_frame (s := s) x a).trans (Frame.scratch run.within _ (by decide))) l u
  exact ⟨_,(run.within.seq search).mono (by omega),ok⟩

theorem again_spec (h : Input s p w x) (j : Fin D) (fr : Scratch x y)
    (low : y.regs 10 = .inr (point j)) (high : y.regs 11 = .inr (edge j)) (a : s.Digit) :
    ∃ z, GenericRAM.ExecWithin s.width again (y.set 17 (.inl a.val)) z (7*d+24) ∧
      Found h (extend j a) z := by
  have hy := h.keep fr
  obtain ⟨m,run,l,u⟩ := split_spec (x := y.set 17 (.inl a.val)) j a hy.one hy.radix rfl low high
  obtain ⟨z,search,ok⟩ := linear_spec h (extend j a)
    ((fr.trans (draw_frame (s := s) y a)).trans (Frame.scratch run.within _ (by decide))) l u
  exact ⟨_,(run.within.seq search).mono (by omega),ok⟩

end
end RAMLib.Online.Weighted
