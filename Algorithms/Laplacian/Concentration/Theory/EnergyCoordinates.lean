import Algorithms.Laplacian.Elimination.Theory.Leverage
import Algorithms.Laplacian.Schur.Theory.Ground
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Coordinates for the concentration proof only. The actual builder
never computes an exact factor or materializes the error matrix. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset Matrix GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n m d : ℕ}

def combine (U : Fin d → Vec n) (y : Vec d) : Vec n := ∑ i, y i • U i

theorem combine_at (U : Fin d → Vec n) (y : Vec d) (i : Fin n) :
    combine U y i = ∑ j, y j * U j i := by simp [combine,Finset.sum_apply]

def Normalized (G : Graph n m) (U : Fin d → Vec n) :=
  ∀ y, G.energy (combine U y) = ∑ i, y i ^ 2

theorem Normalized.unit {G : Graph n m} {U : Fin d → Vec n}
    (h : Normalized G U) (i : Fin d) : G.energy (U i) = 1 := by
  simpa [combine,Pi.single_apply,ite_smul] using h (Pi.single i 1)

private theorem adjoint_sum (l : List (Edit n)) (V : Fin n → Vec n) (x : Vec n) :
    combine (fun j => MatrixAlgorithms.SparseFactor.run (transposed l) (V j)) x =
      MatrixAlgorithms.SparseFactor.run (transposed l) (combine V x) := by
  apply dotProduct_eq
  intro y
  rw [dotProduct_comm,dotProduct_comm _ y]
  simp only [combine,dotProduct_sum,dotProduct_smul,← adjoint]

theorem coordinates (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) :
    ∃ U : Fin n → Vec (n+1), Normalized (grounded G d (fun i => (pos i).le)) U ∧
      ∀ x : Vec n, ∃ y, combine U y = Fin.cons 0 x := by
  let net := system_network G d (fun i => (pos i).le)
  let strict := system_strict G d pos
  let F := factor net strict (List.finRange n)
  let p := fun i => Real.sqrt (F.pivot i)
  have nz (i) : p i ≠ 0 := (Real.sqrt_pos.mpr (F.pos i)).ne'
  let V : Fin n → Vec n := fun i => Pi.single i (p i)⁻¹
  let U : Fin n → Vec (n+1) := fun i => Fin.cons (0:ℝ) (MatrixAlgorithms.SparseFactor.run (transposed F.ops) (V i))
  have eq (y : Vec n) : combine U y =
      Fin.cons 0 (MatrixAlgorithms.SparseFactor.run (transposed F.ops) (fun i => y i / p i)) := by
    have scale : (fun i => y i / p i) = combine V y := by
      funext i
      simp [combine_at,V,Pi.single_apply,mul_ite,div_eq_mul_inv]
    rw [scale,← adjoint_sum]
    funext i
    cases i using Fin.cases <;> simp [combine_at,U]
  refine ⟨U,?_,?_⟩
  · intro y
    rw [eq,grounded_energy,← system_energy,
      exact_factor net strict (show Complete (List.finRange n) from List.mem_finRange)]
    change diagEnergy F.pivot (fun i => y i / p i) = _
    apply sum_congr rfl
    intro i _
    rw [div_pow,show p i ^ 2 = F.pivot i from Real.sq_sqrt (F.pos i).le]
    exact mul_div_cancel₀ _ (F.pos i).ne'
  intro x
  obtain ⟨y,rfl⟩ := onto (transposed F.ops) x
  refine ⟨fun i => y i * p i,?_⟩
  rw [eq]
  simp [nz]

def form (A : Mat n) (x y : Vec n) := dotProduct x (A *ᵥ y)

def potential (U : Fin d → Vec n) (E : Mat n) :=
  ∑ i, ∑ j, (form E (U i) (U j))^2

theorem potential_nonneg (U : Fin d → Vec n) (E : Mat n) : 0 ≤ potential U E :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem quad_bound (U : Fin d → Vec n) (E : Mat n) (y : Vec d) :
    (quad E (combine U y))^2 ≤ potential U E * (∑ i, y i ^ 2)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d × Fin d))
    (fun ij => form E (U ij.1) (U ij.2)) (fun ij => y ij.1 * y ij.2)
  have eq : quad E (combine U y) = ∑ i, ∑ j, form E (U i) (U j) * (y i * y j) := by
    simp only [quad,combine,mulVec_sum,mulVec_smul,sum_dotProduct,smul_dotProduct,
      dotProduct_sum,dotProduct_smul,smul_eq_mul,mul_sum,form]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp only [Fintype.sum_prod_type,mul_pow,← mul_sum,← sum_mul] at h
  rw [eq]
  simpa only [potential,sq] using h

theorem small_of_potential {G : Graph (n+1) m} {U : Fin n → Vec (n+1)}
    (norm : Normalized G U) (span : ∀ x : Vec n, ∃ y, combine U y = Fin.cons 0 x)
    {E : Mat (n+1)} (h : potential U E ≤ 1/4) :
    Small (restrict G.lap) (restrict E) := by
  intro x
  obtain ⟨y,eq⟩ := span x
  rw [restrict_energy,restrict_energy,← eq]
  change |quad E (combine U y)| ≤ G.energy (combine U y) / 2
  rw [norm]
  have sq := (quad_bound U E y).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have nn : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [abs_le]
  constructor <;> nlinarith only [nn,sq]

end
end GraphAlgorithms.Elim
