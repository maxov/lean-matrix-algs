module

public import AlgorithmMath.Foundations.Probability.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integer word specifies a half-open subinterval of [0,1).
A full cell contained in one output interval is an exact certificate.
If only the left endpoint is tested, the possible discrepancy is
charged once per output interval. -/
@[expose] public section
namespace RAMLib.Random
open Finset
noncomputable section

variable {R : ℕ} {β : Type}

def point (j : Fin R) := (j.val : ℝ) / R
def edge (j : Fin R) := ((j.val : ℝ)+1) / R

theorem unit (j : Fin R) : point j ∈ Set.Ico (0:ℝ) 1 := by
  have h : (0:ℝ) < R := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  exact ⟨by unfold point; positivity, (div_lt_one h).mpr (by exact_mod_cast j.isLt)⟩

theorem point_lt (j : Fin R) : point j < edge j :=
  div_lt_div_of_pos_right (lt_add_one _) (by exact_mod_cast Nat.zero_lt_of_lt j.isLt)

theorem edge_le (j : Fin R) : edge j ≤ 1 := by
  have h : (0:ℝ) < R := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  exact (div_le_one h).mpr (by exact_mod_cast j.isLt)

structure Bin where
  lo : ℝ
  hi : ℝ
  left : 0 ≤ lo
  valid : lo ≤ hi
  right : hi ≤ 1

namespace Bin

def width (I : Bin) := I.hi - I.lo
def Holds (I : Bin) (u : ℝ) := I.lo ≤ u ∧ u < I.hi
def Inside (I : Bin) (j : Fin R) := I.lo ≤ point j ∧ edge j ≤ I.hi

variable (I : Bin)

theorem inside_holds {j : Fin R} (h : I.Inside j) : I.Holds (point j) :=
  ⟨h.1,(point_lt j).trans_le h.2⟩

theorem lower [DecidableEq β] (g : Fin R → β) (b : β) (pos : 0 < R)
    (hit : ∀ j, I.Inside j → g j = b) :
    I.width ≤ mass g b + 2/R := by
  let a := ⌈I.lo*R⌉₊
  let c := ⌊I.hi*R⌋₊
  have hp : (0:ℝ) < R := by exact_mod_cast pos
  have cap : c ≤ R := Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right I.right hp.le)
  let f (x : Fin (c-a)) : Fin R := ⟨a+x.val,by omega⟩
  have good (x : Fin (c-a)) : g (f x) = b := by
    apply hit
    refine ⟨(le_div_iff₀ hp).mpr ((Nat.le_ceil _).trans ?_),(div_le_iff₀ hp).mpr ?_⟩
    · exact_mod_cast (Nat.le_add_right a x.val)
    exact le_trans (by exact_mod_cast (show a+x.val+1 ≤ c by omega))
      (Nat.floor_le (mul_nonneg (I.left.trans I.valid) hp.le))
  have le : c-a ≤ #{j | g j = b} := by
    simpa using card_le_card_of_injOn f (s := univ) (t := {j | g j = b})
      (fun x _ => by simp [good])
      (fun x _ y _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
  have h : (c:ℝ) ≤ a + (#{j | g j = b} : ℝ) := by exact_mod_cast (by omega : c ≤ a + #{j | g j = b})
  rw [mass,mean,sum_boole,Fintype.card_fin,← add_div,le_div_iff₀ hp,width]
  have al : (a:ℝ) < I.lo*R+1 := Nat.ceil_lt_add_one (mul_nonneg I.left hp.le)
  have ch : I.hi*R < (c:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

theorem upper [DecidableEq β] (g : Fin R → β) (b : β) (pos : 0 < R)
    (cert : ∀ j, g j = b → I.Inside j) :
    mass g b ≤ I.width := by
  let a := ⌈I.lo*R⌉₊
  let c := ⌊I.hi*R⌋₊
  have hp : (0:ℝ) < R := by exact_mod_cast pos
  have fit (j : Fin R) (hj : g j = b) : a ≤ j.val ∧ j.val+1 ≤ c := by
    have e := cert j hj
    refine ⟨Nat.ceil_le.mpr ((le_div_iff₀ hp).mp e.1),Nat.le_floor ?_⟩
    simpa using (div_le_iff₀ hp).mp e.2
  have cap : #{j | g j = b} ≤ c-a := by
    have hs (j : Fin R) (hj : j ∈ ({j | g j = b} : Finset (Fin R))) := fit j (mem_filter.mp hj).2
    rw [← card_range (c-a)]
    refine card_le_card_of_injOn (fun j => j.val-a) ?_ ?_
    · intro j hj
      have := hs j hj
      exact mem_range.mpr (by dsimp; omega)
    intro i hi j hj h
    have := hs i hi
    have := hs j hj
    exact Fin.ext (by dsimp at h; omega)
  rw [mass,mean,sum_boole,Fintype.card_fin,div_le_iff₀ hp,width]
  apply le_trans (Nat.cast_le.mpr cap)
  by_cases h : a ≤ c
  · rw [Nat.cast_sub h]
    have al : I.lo*R ≤ (a:ℝ) := Nat.le_ceil _
    have ch : (c:ℝ) ≤ I.hi*R := Nat.floor_le (mul_nonneg (I.left.trans I.valid) hp.le)
    linarith
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
  exact mul_nonneg (sub_nonneg.mpr I.valid) hp.le

end Bin

/-- A finite inverse CDF, including bins of zero probability. -/
structure Partition (β : Type) [Fintype β] where
  bin : β → Bin
  total : ∑ i, (bin i).width = 1
  select : Set.Ico (0:ℝ) 1 → β
  correct : ∀ u i, select u = i ↔ (bin i).Holds u.val

namespace Partition
variable [Fintype β] [DecidableEq β] (P : Partition β)

def draw (j : Fin R) := P.select ⟨_,unit j⟩

theorem covers (pos : 0 < R) : Covers (P.draw (R := R))
    (fun i => (P.bin i).width) (Fintype.card β * (2/(R:ℝ))) := by
  refine Covers.of_loss (by positivity) P.total (fun i => sub_nonneg.mpr (P.bin i).valid)
    (fun i => (P.bin i).lower _ _ pos ?_)
  intro j hj
  exact (P.correct _ _).mpr ((P.bin i).inside_holds hj)

def certify (j : Fin R) : Option β :=
  if edge j ≤ (P.bin (P.draw j)).hi then some (P.draw j) else none

omit [DecidableEq β] in
theorem certified (j : Fin R) (i : β) :
    P.certify j = some i ↔ (P.bin i).Inside j := by
  constructor
  · unfold certify
    split
    · rintro h
      cases h
      exact ⟨((P.correct _ _).mp (rfl : P.select ⟨_,unit j⟩ = P.draw j)).1,by assumption⟩
    simp
  intro h
  have eq : P.draw j = i := (P.correct _ _).mpr ((P.bin i).inside_holds h)
  simp [certify,eq,h.2]

theorem exact_bounds (pos : 0 < R) (i : β) :
    let p := mass (P.certify (R := R)) (some i)
    p ≤ (P.bin i).width ∧ (P.bin i).width ≤ p + 2/R :=
  ⟨(P.bin i).upper _ _ pos (fun j => (P.certified j i).mp),
   (P.bin i).lower _ _ pos (fun j => (P.certified j i).mpr)⟩

end Partition
end
end RAMLib.Random
