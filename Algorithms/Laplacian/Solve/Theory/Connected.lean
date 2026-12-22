import Algorithms.Laplacian.Solve.Theory.Singular
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Consistency for ordinary connected Laplacians. Edges are undirected
and only positive conductances can connect different components. -/
namespace GraphAlgorithms.Graph
open Matrix Finset
open MatrixAlgorithms (Vec)
noncomputable section
variable {n m : ℕ} {G : Graph n m}

def PositiveConnected (G : Graph n m) :=
  ∀ i j, Relation.EqvGen (fun x y =>
    ∃ e, G.src e = x ∧ G.dst e = y ∧ 0 < G.weight e) i j

theorem PositiveConnected.constant (h : G.PositiveConnected) {x : Vec n}
    (same : ∀ e, 0 < G.weight e → x (G.src e) = x (G.dst e)) (i j : Fin n) : x i = x j := by
  induction h i j with
  | rel a b edge =>
    obtain ⟨e,rfl,rfl,hp⟩ := edge
    exact same e hp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem PositiveConnected.covers (h : G.PositiveConnected) (hn : 1 < n)
    (i : Fin n) : ∃ e, G.src e = i ∨ G.dst e = i := by
  obtain ⟨j,ne⟩ := Fintype.exists_ne_of_one_lt_card (by simpa using hn) i
  by_contra! missing
  have eq := h.constant (x := Pi.single i 1) (fun e _ => by
    simp [Pi.single_eq_of_ne (missing e).1,Pi.single_eq_of_ne (missing e).2]) i j
  simp [Pi.single_eq_of_ne ne] at eq

theorem lap_sum_zero (G : Graph n m) (x : Vec n) : ∑ i, (G.lap *ᵥ x) i = 0 := by
  have null : G.lap *ᵥ (fun _ => 1) = 0 :=
    G.lap_zero_of_energy (by simp [energy_eq])
  have h : (fun _ => (1:ℝ)) ⬝ᵥ (G.lap *ᵥ x) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,G.lap_symm,null,zero_dotProduct]
  simpa [dotProduct] using h

/-- Adding the sum functional makes an invertible operator. This is
only an existence argument and contributes no steps to the program. -/
theorem PositiveConnected.centered (h : G.PositiveConnected) (hn : 0 < n)
    {b : Vec n} (hb : ∑ i, b i = 0) :
    ∃! x, G.lap *ᵥ x = b ∧ ∑ i, x i = 0 := by
  let A : Vec n →ₗ[ℝ] Vec n :=
    { toFun := fun x => G.lap *ᵥ x + (fun _ => ∑ i, x i)
      map_add' := by
        intro x y
        ext i
        simp [mulVec_add,sum_add_distrib,add_add_add_comm]
      map_smul' := by
        intro c x
        ext i
        simp [mulVec_smul,Finset.mul_sum,mul_add] }
  have hp : (n:ℝ) ≠ 0 := by positivity
  have solve (x) (hx : A x = b) : G.lap *ᵥ x = b ∧ ∑ i, x i = 0 := by
    change G.lap *ᵥ x + (fun _ => ∑ i, x i) = b at hx
    have eq := congrArg (fun y : Vec n => ∑ i, y i) hx
    simp only [Pi.add_apply,sum_add_distrib,lap_sum_zero,zero_add,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,hb] at eq
    have zero := (mul_eq_zero.mp eq).resolve_left hp
    exact ⟨by simpa [zero,show (fun _ : Fin n => (0:ℝ)) = 0 from rfl] using hx,zero⟩
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    change G.lap *ᵥ x + (fun _ => ∑ i, x i) = 0 at hx
    have eq := congrArg (fun y : Vec n => ∑ i, y i) hx
    simp only [Pi.add_apply,sum_add_distrib,lap_sum_zero,zero_add,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Pi.zero_apply,mul_zero] at eq
    have zero := (mul_eq_zero.mp eq).resolve_left hp
    have null : G.lap *ᵥ x = 0 := by simpa [zero,show (fun _ : Fin n => (0:ℝ)) = 0 from rfl] using hx
    have energy : G.energy x = 0 := by rw [energy,null,dotProduct_zero]
    rw [energy_eq] at energy
    have same (e : Fin m) (pos : 0 < G.weight e) : x (G.src e) = x (G.dst e) := by
      have term := (sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (G.nonneg j) (sq_nonneg (x (G.src j) - x (G.dst j))))).mp energy e (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp term).resolve_left pos.ne'))
    funext i
    rw [sum_congr rfl (fun j _ => h.constant same j i),sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at zero
    exact (mul_eq_zero.mp zero).resolve_left hp
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj b
  refine ⟨x,solve x hx,?_⟩
  rintro y ⟨hy,zero⟩
  apply inj
  rw [hx]
  change G.lap *ᵥ y + (fun _ => ∑ i, y i) = b
  simp [hy,zero]; rfl

end
end GraphAlgorithms.Graph
