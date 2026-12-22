import Algorithms.Foundations.Sequence.Numbering
import Mathlib.Data.Fintype.Option

/-! Number the singleton first, then ordinary rows in the tie-breaking
order of seed selection. Each ordinary row has two consecutive signs. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {I : Type} [Fintype I]

def options (I : Type) [Fintype I] : List (Option I) :=
  none :: (univ : Finset I).toList.reverse.map some

theorem options_length : (options I).length = Fintype.card (Option I) := by simp [options]

def rowAt (i : Fin (Fintype.card (Option I))) := (options I).get (i.cast options_length.symm)

theorem rowAt_list : List.ofFn (rowAt (I := I)) = options I := by
  apply List.ext_getElem
  · simp [options_length]
  intro i hi h
  rw [List.getElem_ofFn]; rfl

theorem options_pos : 0 < Fintype.card (Option I) := by simp

theorem options_nodup : (options I).Nodup := by
  rw [options,List.nodup_cons]
  exact ⟨by simp,List.Nodup.map (Option.some_injective _) (by simp [nodup_toList])⟩

theorem options_perm : (options I).Perm (univ : Finset (Option I)).toList := by
  apply (List.perm_ext_iff_of_nodup options_nodup (nodup_toList _)).mpr
  rintro (_|i) <;> simp [options]

theorem rowAt_inj : Function.Injective (rowAt (I := I)) := by
  intro i j eq
  exact Fin.ext (congrArg (@Fin.val (options I).length) (options_nodup.get_inj_iff.mp eq))

def rowOrder (I : Type) [Fintype I] : Fin (Fintype.card (Option I)) ≃ Option I :=
  Equiv.ofBijective rowAt ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rowAt_inj,Fintype.card_fin _⟩)

theorem rowOrder_zero (i : Fin (Fintype.card (Option I))) :
    rowOrder I i = none ↔ i.val = 0 := by
  have zero : rowOrder I ⟨0,options_pos⟩ = none := rfl
  rw [← zero,Equiv.apply_eq_iff_eq,Fin.ext_iff]

def testNumber (i : I) := ((rowOrder I).symm (some i)).val - 1

theorem testNumber_succ (i : I) :
    testNumber i + 1 = ((rowOrder I).symm (some i)).val := by
  have h : ((rowOrder I).symm (some i)).val ≠ 0 := by
    rw [ne_eq,← rowOrder_zero,(rowOrder I).apply_symm_apply]
    simp
  unfold testNumber
  omega

theorem testNumber_lt (i : I) : testNumber i < Fintype.card I := by
  have h := ((rowOrder I).symm (some i)).isLt
  rw [← testNumber_succ,Fintype.card_option] at h
  omega

theorem testNumber_injective : Function.Injective (testNumber (I := I)) := by
  intro i j eq
  apply Option.some.inj
  apply (rowOrder I).symm.injective
  exact Fin.ext (by rw [← testNumber_succ,← testNumber_succ,eq])

def testOrder (I : Type) [Fintype I] : I ≃ Fin (Fintype.card I) :=
  Equiv.ofBijective (fun i => ⟨testNumber i,testNumber_lt i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ eq => testNumber_injective (congrArg Fin.val eq),(Fintype.card_fin _).symm⟩)

theorem testOrder_list :
    List.ofFn (testOrder I).symm = (univ : Finset I).toList.reverse := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_ofFn]
  apply (testOrder I).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change i = testNumber _
  apply Nat.succ.inj
  simp only [Nat.succ_eq_add_one,testNumber_succ]
  have p : i+1 < Fintype.card (Option I) := by simp at hj; simp; omega
  suffices (rowOrder I) ⟨i+1,p⟩ = some ((univ : Finset I).toList.reverse[i]) by
    exact congrArg Fin.val ((rowOrder I).eq_symm_apply.mpr this)
  change rowAt _ = _
  simp [rowAt,options]

/-- The two signs occupy adjacent rows, starting at the first
ordinary membership after the special row numbered zero. -/
def signedOrder (I : Type) [Fintype I] : I × Bool ≃ Fin (Fintype.card (I × Bool)) :=
  RAMLib.Sequence.pairedNumbering testNumber testNumber_lt testNumber_injective

theorem signedOrder_val (i : I) (b : Bool) :
    (signedOrder I (i,b)).val = testNumber i * 2 + b.toNat := rfl

def signedVector {α : Type} (x : I × Bool → α) := x ∘ (signedOrder I).symm

end GraphAlgorithms.Congestion.Network
