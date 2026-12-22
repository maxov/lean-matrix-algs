import Algorithms.Laplacian.Concentration.Theory.PivotExponential
import Algorithms.Laplacian.Elimination.Theory.Incidence.Risk

/-! A two-sided exponential barrier. Before any threshold crossing the
remaining graph is bounded by the original graph plus the errors so far. -/
namespace GraphAlgorithms.Elim.MGF
open MatrixAlgorithms (Vec)
noncomputable section
open Finset Matrix GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor Moment
variable {n m d r : ℕ} {G : Graph n m} {U : Fin d → Vec n}
  {a : Store n} {k : Fin n} {s : ℝ} {E : Mat n} {A : Mat d}

def Safe (A : Mat d) := ∀ v, |quad A v| ≤ (v ⬝ᵥ v)/2

def Envelope (U : Fin d → Vec n) (a : Store n) (E : Mat n) :=
  ∀ v, (graph a.edges).energy (combine U v) ≤ (v ⬝ᵥ v) + quad (comp U E) v

theorem start_envelope (norm : Normalized G U) (hr : 0 < r) :
    Envelope U (initial (split G r hr)) 0 := by
  intro v
  have eq : (graph (split G r hr)).energy (combine U v) = G.energy (combine U v) := by
    simp [Graph.energy,split_lap]
  change (graph (split G r hr)).energy _ ≤ _
  rw [eq,norm,comp_zero]
  simp [quad,dotProduct,sq]

theorem Envelope.next (env : Envelope U a E) (zero : a.diag k = 0)
    (t : Tape (degree a.edges k)) : Envelope U (a.step k t) (E + a.delta k t) := by
  intro v
  have prev := env v
  rw [comp_quad] at prev
  rw [comp_quad,delta_eq zero]
  let x := combine U v
  let B := (graph a.edges).lap
  let C := (graph (update a.edges k t)).lap
  have eq : quad (E+(C-schur B k)) x = quad E x + (quad C x - quad (schur B k) x) := by
    rw [show quad (E+(C-schur B k)) x = quad E x + quad (C-schur B k) x from
      form_add _ _ _ _,quad_sub]
  have dec : quad (schur B k) x ≤ quad B x := by
    rw [schur_energy (lap_network _)]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) ((lap_network _).diag _))
  change quad B x ≤ _ + quad E x at prev
  change quad C x ≤ _ + quad (E+(C-schur B k)) x
  rw [eq]
  linarith only [prev,dec]

theorem Envelope.live (env : Envelope U a E) (safe : Safe (comp U E)) : Live U a.edges := by
  intro v
  linarith only [env v,(abs_le.mp (safe v)).2,norm_nn v]

theorem sym_next (h : (comp U E).IsHermitian) (zero : a.diag k = 0)
    (t : Tape (degree a.edges k)) : (comp U (E + a.delta k t)).IsHermitian := by
  rw [comp_add,comp_delta U zero]
  apply h.add
  apply IsHermitian.sub _ (fill_sym _ _ _)
  unfold IsHermitian
  rw [conjTranspose_sum]
  exact sum_congr rfl fun _ _ => (sym_comp (lap_network _) U).eq

theorem safe_small {G : Graph (n+1) m} {U : Fin n → Vec (n+1)} {E : Mat (n+1)}
    (norm : Normalized G U) (span : ∀ x : Vec n, ∃ y, combine U y = Fin.cons 0 x)
    (safe : Safe (comp U E)) : Small (GraphAlgorithms.Schur.restrict G.lap) (GraphAlgorithms.Schur.restrict E) := by
  intro x
  obtain ⟨v,eq⟩ := span x
  rw [restrict_energy,restrict_energy,← eq,← comp_quad]
  change _ ≤ G.energy (combine U v) / 2
  rw [norm]
  simpa only [dotProduct,sq] using safe v

def barrier (s : ℝ) (A : Mat d) := phi (s • A) + phi ((-s) • A)

theorem barrier_nn (s : ℝ) (A : Mat d) : 0 ≤ barrier s A := add_nonneg (nonneg _) (nonneg _)

theorem barrier_bad (h : A.IsHermitian) (hs : 1 ≤ s) (bad : ¬Safe A) :
    Real.exp (s/2) ≤ barrier s A := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨v,hv⟩ := bad
  have pos : 0 < s := by linarith
  unfold barrier
  rcases lt_abs.mp hv with p|p
  · refine (detects (sym_smul h s) v ?_).trans (le_add_of_nonneg_right (nonneg _))
    rw [quad_smul]
    linarith only [mul_lt_mul_of_pos_left p pos]
  · refine (detects (sym_smul h (-s)) v ?_).trans (le_add_of_nonneg_left (nonneg _))
    rw [quad_smul]
    linarith only [mul_lt_mul_of_pos_left p pos]

theorem barrier_step (norm : Normalized G U) (light : Bounded G r a.edges)
    (hr : 0 < r) (hs : 1 ≤ s) (large : 16*s^2 ≤ r)
    (live : Live U a.edges) {V : Finset (Fin n)} (ne : V.Nonempty)
    (zero : ∀ k ∈ V, a.diag k = 0) (h : (comp U E).IsHermitian) :
    (∑ k ∈ V, avg (weights a.edges k)
      (fun t => barrier s (comp U (E + a.delta k t)))) / V.card ≤
      (1 + 3 / V.card) * barrier s (comp U E) := by
  have hp : 1 ≤ |s| := hs.trans (le_abs_self _)
  have a₁ := uniform_mgf norm light hr hp large live ne zero (sym_smul h s)
  have a₂ := uniform_mgf norm light hr (show 1 ≤ |-s| by rwa [abs_neg])
    (by rwa [neg_sq]) live ne zero (sym_smul h (-s))
  simp only [barrier,comp_add,smul_add,Moment.add,sum_add_distrib,add_div,mul_add]
  exact add_le_add a₁ a₂

end
end GraphAlgorithms.Elim.MGF
