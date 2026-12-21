import AlgorithmMath.Graph.Cut.Basic
import Mathlib.Order.Interval.Finset.Fin

/-! Threshold semantics for an ascending sweep. A single scan over strict
gaps suffices for the two signs, because expansion is complement-invariant. -/
namespace GraphAlgorithms.Sweep
open MatrixAlgorithms (Vec)
noncomputable section
open Finset
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

variable {n m : ℕ} {π : Order n} {x : Vec n} {S : Finset (Fin n)} {k : ℕ}

def pref (π : Order n) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => (π.symm i).val < k)

@[simp] theorem mem_pref {i : Fin n} : i ∈ pref π k ↔ (π.symm i).val < k := by
  simp [pref]

theorem card_pref (π : Order n) (h : k ≤ n) : (pref π k).card = k := by
  rcases lt_or_eq_of_le h with hk|rfl
  · have eq : pref π k = (Iio (⟨k,hk⟩ : Fin n)).map π.toEmbedding := by
      ext i
      rw [mem_pref, mem_map]
      constructor
      · intro hi
        exact ⟨π.symm i, mem_Iio.mpr hi, π.apply_symm_apply i⟩
      · rintro ⟨j, hj, rfl⟩
        change (π.symm (π j)).val < k
        rw [π.symm_apply_apply]
        exact (show j < (⟨k,hk⟩ : Fin n) from mem_Iio.mp hj)
    rw [eq, card_map, Fin.card_Iio]
  · have eq : pref π k = univ := by ext i; simp [(π.symm i).isLt]
    rw [eq, card_univ, Fintype.card_fin]

/-- Exactly a strict score break, never a split inside a tie. -/
def Gap (x : Vec n) (π : Order n) (k : ℕ) : Prop :=
  ∃ a b : Fin n, a.val + 1 = k ∧ b.val = k ∧ x (π a) < x (π b)

theorem Gap.bounds (h : Gap x π k) : 0 < k ∧ k < n := by
  obtain ⟨a,b,rfl,e,_⟩ := h
  omega

def Lower (x : Vec n) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, x i < x j

/-- Both signs are permitted. The cardinality bound chooses a smaller side. -/
def Candidate (x : Vec n) (S : Finset (Fin n)) : Prop :=
  Cut.Valid S ∧ 2*S.card ≤ n ∧ (Lower x S ∨ Lower x Sᶜ)

def Best (G : Graph n m) (x : Vec n) (S : Finset (Fin n)) : Prop :=
  Candidate x S ∧ ∀ U, Candidate x U → Cut.expansion G S ≤ Cut.expansion G U

theorem Gap.lower (h : Gap x π k) (sorted : Monotone (x ∘ π)) : Lower x (pref π k) := by
  obtain ⟨a,b,ha,hb,lt⟩ := h
  intro i hi j hj
  rw [mem_pref] at hi hj
  have l : π.symm i ≤ a := Fin.le_def.mpr (by omega)
  have r : b ≤ π.symm j := Fin.le_def.mpr (by omega)
  have e := lt_of_le_of_lt (sorted l) (lt_of_lt_of_le lt (sorted r))
  simpa using e

theorem Lower.prefix_eq (h : Lower x S) (sorted : Monotone (x ∘ π)) :
    S = pref π S.card := by
  have hc : S.card ≤ n := by simpa using S.card_le_univ
  apply Finset.eq_of_subset_of_card_le _ (card_pref π hc).le
  intro i hi
  have sub : pref π ((π.symm i).val + 1) ⊆ S := by
    intro j hj
    rw [mem_pref] at hj
    by_contra hn
    have le : π.symm j ≤ π.symm i := Fin.le_def.mpr (by omega)
    have bad := sorted le
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at bad
    exact (not_lt_of_ge bad) (h i hi j hn)
  have bound := card_le_card sub
  rw [card_pref π (π.symm i).isLt] at bound
  exact mem_pref.mpr bound

theorem Lower.gap (h : Lower x S) (sorted : Monotone (x ∘ π)) (valid : Cut.Valid S) :
    Gap x π S.card := by
  obtain ⟨hp, hh⟩ := valid
  let a : Fin n := ⟨S.card - 1, by omega⟩
  let b : Fin n := ⟨S.card, hh⟩
  refine ⟨a,b,show S.card - 1 + 1 = S.card by omega,rfl, h (π a) ?_ (π b) ?_⟩
  · rw [h.prefix_eq sorted, mem_pref, π.symm_apply_apply]
    exact Nat.sub_lt hp (by decide)
  · rw [h.prefix_eq sorted, mem_pref, π.symm_apply_apply]
    exact lt_irrefl _

theorem exists_gap (sorted : Monotone (x ∘ π)) (nonconst : ∃ i j, x i < x j) :
    ∃ k, Gap x π k := by
  obtain ⟨i,j,lt⟩ := nonconst
  let A : Finset (Fin n) := univ.filter (fun a => x a < x j)
  have lower : Lower x A := by
    simp only [Lower, A, mem_filter, mem_univ, true_and, not_lt]
    exact fun _ h _ k => lt_of_lt_of_le h k
  have hj : j ∉ A := by simp [A]
  have valid : Cut.Valid A := by
    refine ⟨card_pos.mpr ⟨i, by simp [A, lt]⟩, ?_⟩
    have hs : A ⊂ univ := ⟨subset_univ _, fun z => hj (z (mem_univ j))⟩
    simpa using card_lt_card hs
  exact ⟨_, lower.gap sorted valid⟩

def side (π : Order n) (k : ℕ) :=
  if n < k+k then (pref π k)ᶜ else pref π k

theorem Gap.candidate (h : Gap x π k) (sorted : Monotone (x ∘ π)) :
    Candidate x (side π k) := by
  have hl := h.lower sorted
  have ⟨hp,hk⟩ := h.bounds
  have card := card_pref π hk.le
  unfold side
  split
  · refine ⟨?_, ?_, Or.inr (by simpa)⟩ <;>
      simp only [Cut.Valid, card_compl, Fintype.card_fin, card] <;> omega
  · refine ⟨?_, ?_, Or.inl hl⟩ <;> simp only [Cut.Valid, card] <;> omega

theorem best_of_min {G : Graph n m} (sorted : Monotone (x ∘ π)) (hk : Gap x π k)
    (least : ∀ l, Gap x π l → Cut.expansion G (pref π k) ≤ Cut.expansion G (pref π l)) :
    Best G x (side π k) := by
  refine ⟨hk.candidate sorted, ?_⟩
  intro U hU
  have eq : Cut.expansion G (side π k) = Cut.expansion G (pref π k) := by
    unfold side
    split <;> simp
  rw [eq]
  rcases hU with ⟨valid, _, a|a⟩
  · simpa only [← a.prefix_eq sorted] using least _ (a.gap sorted valid)
  · have good : Cut.Valid Uᶜ := by
      simp only [Cut.Valid, card_compl, Fintype.card_fin]
      unfold Cut.Valid at valid
      omega
    simpa only [← a.prefix_eq sorted, Cut.expansion_compl] using least _ (a.gap sorted good)

end
end GraphAlgorithms.Sweep
