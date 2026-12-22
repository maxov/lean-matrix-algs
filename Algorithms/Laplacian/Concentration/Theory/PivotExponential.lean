import Algorithms.Laplacian.Concentration.Theory.FillMatrix

/-! First condition on the pivot, then charge the expected fill to its
star. The uniform pivot pool may omit the grounded vertex. -/
namespace GraphAlgorithms.Elim.MGF
open MatrixAlgorithms (Vec)
noncomputable section
open Finset Matrix GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor Moment
variable {n m d r : ℕ} {G : Graph n m} {U : Fin d → Vec n}
  {a : Store n} {k : Fin n} {s : ℝ} {H : Mat d}

theorem corrected (norm : Normalized G U) (light : Bounded G r a.edges)
    (hr : 0 < r) (hs : 1 ≤ |s|) (large : 16*s^2 ≤ r)
    (zero : a.diag k = 0) (h : H.IsHermitian) :
    avg (weights a.edges k) (fun t => phi (H + s • comp U (a.delta k t))) ≤
      phi (H + (1/4 : ℝ) • fill U a.edges k) := by
  let Z := sample U a.edges k
  let w := weights a.edges k
  let M := meanMat (law w) Z
  have eq (t : Tape (degree a.edges k)) :
      H + s • comp U (a.delta k t) =
      H + (1/4 : ℝ) • fill U a.edges k + ∑ i, adjusted s (Z (t i)) M := by
    rw [comp_delta U zero]
    simp only [adjusted,sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,add_smul,smul_sub]
    change H + (s • (∑ i, Z (t i)) - s • fill U a.edges k) =
      H + (1/4 : ℝ) • fill U a.edges k +
        (s • (∑ i, Z (t i)) - (s • fill U a.edges k + (1/4 : ℝ) • fill U a.edges k))
    abel
  simp_rw [eq]
  exact batch_mgf (weights_pos a.edges k) hs large
    (fun _ => sym_comp (lap_network _) U) (sample_thin norm light hr k)
    (h.add (sym_smul (fill_sym _ _ _) _)) univ

def Live (U : Fin d → Vec n) (L : Bag n) :=
  ∀ v, (graph L).energy (combine U v) ≤ 2 * (v ⬝ᵥ v)

private theorem star_le (L : Bag n) (k : Fin n) (x : Vec n) :
    (graph (star L k)).energy x ≤ (graph L).energy x := by
  have eq : (graph (star L k)).energy x + (graph (rest L k)).energy x =
      (graph L).energy x := by
    simpa only [energy,List.map_append,List.sum_append] using ((partition L k).map (cost x)).sum_eq
  exact (le_add_of_nonneg_right (Graph.energy_nonneg _ _)).trans_eq eq

theorem pivot_mgf (norm : Normalized G U) (light : Bounded G r a.edges)
    (hr : 0 < r) (hs : 1 ≤ |s|) (large : 16*s^2 ≤ r)
    (live : Live U a.edges) (zero : a.diag k = 0) (h : H.IsHermitian) :
    avg (weights a.edges k) (fun t => phi (H + s • comp U (a.delta k t))) ≤
      ∑ i, Real.exp (h.eigenvalues i) *
        (1 + 3/4 * (graph (star a.edges k)).energy (combine U (axis h i))) := by
  let X := (1/4 : ℝ) • fill U a.edges k
  have b (v) : 0 ≤ quad X v ∧
      quad X v ≤ 1/4 * (graph (star a.edges k)).energy (combine U v) := by
    unfold X
    rw [quad_smul]
    obtain ⟨nn,le⟩ := fill_bound U a.edges k v
    exact ⟨by positivity,mul_le_mul_of_nonneg_left le (by norm_num)⟩
  have band : Band (1/2) X := by
    intro v
    refine ⟨(b v).1,(b v).2.trans ?_⟩
    linarith only [(star_le a.edges k (combine U v)).trans (live v)]
  have half : Half X := half_of_quad (sym_smul (fill_sym _ _ _) _) fun v => by
    rw [abs_of_nonneg (band v).1]
    linarith only [(band v).2]
  refine (corrected norm light hr hs large zero h).trans
    ((local_bound h (sym_smul (fill_sym _ _ _) _) half).trans ?_)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have sq := square_le (sym_smul (fill_sym _ _ _) _) band (axis h i)
  have le := (b (axis h i)).2
  dsimp only [X] at le
  linarith only [sq,le]

theorem uniform_mgf (norm : Normalized G U) (light : Bounded G r a.edges)
    (hr : 0 < r) (hs : 1 ≤ |s|) (large : 16*s^2 ≤ r)
    (live : Live U a.edges) {V : Finset (Fin n)} (ne : V.Nonempty)
    (zero : ∀ k ∈ V, a.diag k = 0) (h : H.IsHermitian) :
    (∑ k ∈ V, avg (weights a.edges k)
      (fun t => phi (H + s • comp U (a.delta k t)))) / V.card ≤
      (1 + 3 / V.card) * phi H := by
  have pos : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr ne
  rw [div_le_iff₀ pos]
  refine (sum_le_sum fun k hk => pivot_mgf norm light hr hs large live (zero k hk) h).trans ?_
  rw [sum_comm,phi_eq h,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have bound : ∑ k ∈ V, (graph (star a.edges k)).energy (combine U (axis h i)) ≤ 4 := by
    have hh := mass_handshake (fun _ : Fin 1 => combine U (axis h i)) a.edges V
    simp only [mass,Fin.sum_univ_one] at hh
    have le := live (axis h i)
    rw [unit] at le
    linarith
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  convert mul_le_mul_of_nonneg_left
    (show (V.card:ℝ) * 1 + 3/4 * (∑ k ∈ V, (graph (star a.edges k)).energy
      (combine U (axis h i))) ≤ (1 + 3/V.card)*V.card by field_simp; linarith)
    (Real.exp_pos (h.eigenvalues i)).le using 1
  ring

end
end GraphAlgorithms.Elim.MGF
