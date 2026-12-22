import Algorithms.Laplacian.Concentration.Theory.BatchExponential
import Algorithms.Laplacian.Concentration.Theory.TraceBudget

/-! Express the actual perturbation as a sum of independent matrices
minus the expected fill in the energy coordinates of the input. -/
namespace GraphAlgorithms.Elim.MGF
open MatrixAlgorithms (Vec)
noncomputable section
open Finset Matrix GraphAlgorithms.Schur Moment MatrixAlgorithms.SparseFactor
variable {n m d r : ℕ} {G : Graph n m} {U : Fin d → Vec n} {L : Bag n}
  {a : Store n} {k : Fin n}

def comp (U : Fin d → Vec n) (E : Mat n) : Mat d :=
  Matrix.of fun i j => form E (U i) (U j)

theorem comp_zero (U : Fin d → Vec n) : comp U 0 = 0 := by
  ext; simp [comp,form]

theorem comp_add (U : Fin d → Vec n) (E F : Mat n) :
    comp U (E+F) = comp U E + comp U F := by ext; simp [comp,form_add]

theorem comp_quad (U : Fin d → Vec n) (E : Mat n) (x : Vec d) :
    quad (comp U E) x = quad E (combine U x) := by
  simp only [quad,combine,mulVec_sum,mulVec_smul,sum_dotProduct,smul_dotProduct,
    dotProduct_sum,dotProduct_smul,smul_eq_mul,mul_sum]
  rw [sum_comm (f := fun j i => x j * (x i * (U i ⬝ᵥ E *ᵥ U j)))]
  change (∑ i, x i * ∑ j, form E (U i) (U j) * x j) = _
  simp only [form,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sym_comp {A : Mat n} (h : Network A) (U : Fin d → Vec n) :
    (comp U A).IsHermitian := by
  have sym : A.IsHermitian := by
    ext i j
    simp [h.symm j i]
  ext i j
  simp only [comp,conjTranspose_apply,star_trivial,of_apply,form]
  rw [move sym,dotProduct_comm]

def sample (U : Fin d → Vec n) (L : Bag n) (k : Fin n) (p : Pair (degree L k)) :=
  comp U (graph [draw L k p]).lap

theorem sample_thin (norm : Normalized G U) (light : Bounded G r L) (hr : 0 < r)
    (k : Fin n) (p : Pair (degree L k)) : Band (1/(r:ℝ)) (sample U L k p) := by
  intro v
  rw [sample,comp_quad]
  change 0 ≤ (graph _).energy _ ∧ (graph _).energy _ ≤ _
  simp only [energy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have h := light.draw k p (combine U v)
  rw [norm] at h
  refine ⟨mul_nonneg (draw L k p).pos.le (sq_nonneg _),?_⟩
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
  simpa only [dotProduct,sq] using h

def fill (U : Fin d → Vec n) (L : Bag n) (k : Fin n) :=
  ∑ _ : Fin (degree L k), meanMat (law (weights L k)) (sample U L k)

theorem fill_sym (U : Fin d → Vec n) (L : Bag n) (k : Fin n) :
    (fill U L k).IsHermitian := by
  unfold IsHermitian fill
  rw [conjTranspose_sum]
  exact sum_congr rfl fun _ _ => (mean_herm _ (Z := sample U L k)
    (fun _ => sym_comp (lap_network _) U)).eq

theorem fill_bound (U : Fin d → Vec n) (L : Bag n) (k : Fin n) (v : Vec d) :
    0 ≤ quad (fill U L k) v ∧ quad (fill U L k) v ≤ (graph (star L k)).energy (combine U v) := by
  let x := combine U v
  have eq : quad (fill U L k) v =
      avg (weights L k) (fun t => (graph (batch L k t)).energy x) := by
    have step (p) : quad (sample U L k p) v = cost x (draw L k p) := by
      rw [sample,comp_quad]
      change (graph _).energy x = _
      simp [energy]
    have expand : quad (fill U L k) v =
        ∑ _ : Fin (degree L k), quad (meanMat (law (weights L k)) (sample U L k)) v := by
      simp only [fill,quad,sum_mulVec,dotProduct_sum]
    simp only [expand,← mean_quad,step,energy,batch,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,Moment.sums]
    exact sum_congr rfl fun i _ =>
      (Moment.single (weights_pos L k) (fun p => cost x (draw L k p)) i).symm
  rw [eq]
  refine ⟨sum_nonneg fun t _ => mul_nonneg (prob_nonneg _ (weights_pos L k) t)
    (Graph.energy_nonneg _ _),?_⟩
  simpa only [mass,Fin.sum_univ_one] using mass_batch (fun _ : Fin 1 => x) L k

theorem comp_delta (U : Fin d → Vec n) (zero : a.diag k = 0) (t : Tape (degree a.edges k)) :
    comp U (a.delta k t) = (∑ i, sample U a.edges k (t i)) - fill U a.edges k := by
  let L := a.edges
  ext i j
  have expected := update_form_mean L k (U i) (U j)
  simp only [graph_form,update,List.map_append,List.sum_append,batch,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply,Moment.add,Moment.const (weights_pos L k),Moment.sums]
    at expected
  have eq (u : Fin (degree L k)) := Moment.single (weights_pos L k)
    (fun p => edgeForm (U i) (U j) (draw L k p)) u
  simp only [eq] at expected
  rw [delta_eq zero]
  simp only [comp,of_apply,form_sub,Matrix.sub_apply,Matrix.sum_apply,fill,meanMat,
    Matrix.smul_apply,smul_eq_mul,sample,graph_form,update,List.map_append,List.sum_append,
    batch,List.map_ofFn,List.sum_ofFn,Function.comp_apply,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  unfold mean at expected
  dsimp [L] at expected
  unfold law
  linarith only [expected]

end
end GraphAlgorithms.Elim.MGF
