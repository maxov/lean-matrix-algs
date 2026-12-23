import Algorithms.Graph.Sweep.Theory.First
import Applications.Cut.Uniform.Sweep.Theory.Scan
import Algorithms.Cut.Common.Theory.FiniteSum

/-! The threshold order used by the controller reduces to an order on
strict breaks of one permutation, including at the upper median. -/
namespace UniformCut.FirstOrder
open GraphAlgorithms
open GraphAlgorithms.Sweep
open MatrixAlgorithms (Vec)
open Finset CutCertificate
noncomputable section
variable {n m : ℕ} {G : GraphAlgorithms.Graph n m} {x : Vec n} {π : Order n}
  {z : Fin n} {A r μ : ℝ} {b : Bool} {p k : ℕ} {S : Finset (Fin n)}

def vertices (x : Vec n) (μ : ℝ) (b : Bool) (r : ℝ) :=
  if b then high x μ r else low x μ r

theorem mem : ∀ i, i ∈ vertices x μ b r ↔ r < Sweep.part b (x i-μ) := by
  intro i
  cases b <;> simp [vertices,high,low,Sweep.part,max_def] <;>
    split_ifs <;> constructor <;> intro h <;> nlinarith

theorem indicate :
    Sweep.side b (fun i => x i-μ) r = Cut.indicator (vertices x μ b r) := by
  funext i
  simp [Sweep.side,Sweep.point,Cut.indicator,mem]
  split <;> simp_all

theorem good_iff :
    Sweep.Good (List.finRange n) (List.finRange m) G.src G.dst G.weight A
      (Cut.indicator S) ↔ 0 < S.card ∧ 2*S.card ≤ n ∧ Cut.expansion G S ≤ A := by
  have eq : (∑ e, G.weight e * mag (Cut.indicator S (G.src e) - Cut.indicator S (G.dst e))) =
      Cut.capacity G S := by
    apply sum_congr rfl
    intro e _
    by_cases l : G.src e ∈ S <;> by_cases r : G.dst e ∈ S <;> simp [Cut.indicator,l,r,mag]
  rw [Sweep.Good,total_finRange,total_finRange,total_finRange,Cut.sum_indicator,eq]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have pos : 0 < (S.card : ℝ) ↔ 0 < S.card := by norm_cast
  have half : 2 * (S.card : ℝ) ≤ (n : ℝ) ↔ 2*S.card ≤ n := by norm_cast
  rw [pos,half]
  apply and_congr_right
  intro hp
  apply and_congr_right
  intro h
  rw [Cut.expansion,Cut.balance,min_eq_left (by omega),div_le_iff₀ (pos.mpr hp)]

theorem signed_lt (hr : 0 ≤ r) {i : Fin n} (hi : i ∈ vertices x μ b r) :
    if b then μ < x i else x i < μ := by
  rw [mem] at hi
  cases b <;> simp [Sweep.part] at hi ⊢ <;> split at hi <;> nlinarith

theorem separation (i : Fin n) (hi : i ∈ vertices x μ b r)
    (j : Fin n) (hj : j ∉ vertices x μ b r) : if b then x j < x i else x i < x j := by
  have h := lt_of_le_of_lt (not_lt.mp (mt (mem j).mpr hj)) ((mem i).mp hi)
  cases b <;> simp [Sweep.part] at h ⊢ <;> split_ifs at h <;> nlinarith

theorem as_break (sorted : Monotone (x ∘ π)) (hz : z.val = n / 2) (hr : 0 ≤ r)
    (good : Sweep.Good (List.finRange n) (List.finRange m) G.src G.dst G.weight A
      (Sweep.side b (fun i => x i-x (π z)) r)) :
    ∃ k, Eligible G x π A k ∧ b = decide (n < k+k) ∧
      vertices x (x (π z)) b r = side π k := by
  rw [indicate,good_iff] at good
  obtain ⟨positive,half,price⟩ := good
  cases b
  · let S := vertices x (x (π z)) false r
    have sep : Lower x S := fun i hi j hj => separation (b := false) i hi j hj
    exact ⟨S.card,⟨sep.gap sorted ⟨positive,by unfold S; omega⟩,by rw [GraphAlgorithms.Sweep.price,← sep.prefix_eq sorted]; exact price⟩,
      by simp [S]; omega,by rw [side,ite_eq_right (by unfold S; omega)]; exact sep.prefix_eq sorted⟩
  · let S := vertices x (x (π z)) true r
    have sep : Lower x Sᶜ := fun i hi j hj =>
      separation (b := true) j (by simpa using hj) i (mem_compl.mp hi)
    have valid : GraphAlgorithms.Cut.Valid Sᶜ := by
      rw [GraphAlgorithms.Cut.Valid,card_compl,Fintype.card_fin]
      unfold S
      omega
    have prefixEq := sep.prefix_eq sorted
    have past : n < Sᶜ.card + Sᶜ.card := by
      have skip : π z ∉ S := by
        intro h
        exact lt_irrefl _ (signed_lt (b := true) hr h)
      have inside := mem_compl.mpr skip
      rw [prefixEq,mem_pref,π.symm_apply_apply] at inside
      omega
    refine ⟨_,⟨sep.gap sorted valid,?_⟩,by simp [past],?_⟩
    · rw [GraphAlgorithms.Sweep.price,← prefixEq,GraphAlgorithms.Cut.expansion_compl]
      exact price
    · rw [side,ite_eq_left past,← prefixEq,compl_compl]

end
end UniformCut.FirstOrder
