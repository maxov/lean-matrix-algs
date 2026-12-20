import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Selection by a uniform ticket and removal by swapping with the last slot. -/
namespace GraphAlgorithms.Elim.Pool
noncomputable section
open Finset MeasureTheory
variable {n m : ℕ}

def index (n : ℕ) (u : ℝ) := ⌊u * n⌋₊

theorem index_lt {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    index n u < n :=
  (Nat.floor_lt (mul_nonneg hu.1 (Nat.cast_nonneg _))).mpr
    (mul_lt_of_lt_one_left (by positivity) hu.2)

theorem uniform {n : ℕ} (i : Fin n) :
    (volume {u : ℝ | u ∈ Set.Ico 0 1 ∧ index n u = i.val}).toReal = 1 / (n:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have eq : {u : ℝ | u ∈ Set.Ico 0 1 ∧ index n u = i.val} =
      Set.Ico (i.val/(n:ℝ)) ((i.val+1)/(n:ℝ)) := by
    ext u
    simp only [Set.mem_ofPred,Set.mem_Ico,div_le_iff₀ hn,lt_div_iff₀ hn]
    constructor
    · exact fun h => (Nat.floor_eq_iff (mul_nonneg h.1.1 hn.le)).mp h.2
    intro h
    have nn := (Nat.cast_nonneg _).trans h.1
    have le : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨⟨nonneg_of_mul_nonneg_left nn hn,
      (mul_lt_mul_iff_left₀ hn).mp (by simpa using h.2.trans_le le)⟩,
      (Nat.floor_eq_iff nn).mpr h⟩
  rw [eq,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right
    (by linarith) hn.le))]
  ring

def slot (u : ℝ) (hu : u ∈ Set.Ico 0 1) : Fin (m+1) :=
  ⟨index (m+1) u,index_lt (Nat.succ_pos _) hu⟩

variable (j : Fin (m+1))

def remove (i : Fin m) : Fin (m+1) := if i.castSucc = j then Fin.last m else i.castSucc

theorem remove_inj : Function.Injective (remove j) := by
  intro a b eq
  unfold remove at eq
  split_ifs at eq <;> simp only [Fin.ext_iff,Fin.val_last,Fin.val_castSucc] at * <;> omega

theorem remove_ne (i : Fin m) : remove j i ≠ j := by
  unfold remove
  split
  · subst j; exact Ne.symm (Fin.castSucc_ne_last i)
  assumption

theorem remove_range (i : Fin (m+1)) (ne : i ≠ j) : ∃ l, remove j l = i := by
  by_cases lt : i.val < m
  · exact ⟨⟨i,lt⟩,ite_eq_right ne⟩
  have last : i = Fin.last m := Fin.ext (by simp; omega)
  have hj : j.val < m := by omega
  exact ⟨⟨j,hj⟩,(ite_eq_left (show (⟨j,hj⟩ : Fin m).castSucc = j from rfl)).trans last.symm⟩

theorem erase {V : Finset (Fin n)} {v : Fin (m+1) → Fin n} (inj : Function.Injective v)
    (mem : ∀ k, k ∈ V ↔ ∃ i, v i = k) (k : Fin n) :
    k ∈ V.erase (v j) ↔ ∃ l, v (remove j l) = k := by
  rw [mem_erase,mem]
  constructor
  · rintro ⟨ne,i,rfl⟩
    obtain ⟨l,e⟩ := remove_range j i (fun eq => ne (congrArg v eq))
    exact ⟨l,congrArg v e⟩
  rintro ⟨l,rfl⟩
  exact ⟨fun e => remove_ne j l (inj e),_,rfl⟩

end
end GraphAlgorithms.Elim.Pool
