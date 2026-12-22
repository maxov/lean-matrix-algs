import Algorithms.Laplacian.Concentration.Theory.EnergyCoordinates
import Algorithms.Laplacian.Concentration.Theory.BatchVariance
import Algorithms.Laplacian.Elimination.Theory.SampledPivot

/-! The increment in the error trace is centered as a matrix. Each
entry in any fixed coordinates is an additive statistic of one batch. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset Matrix GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor Moment
variable {n : ℕ} {a : Store n} {k : Fin n}

theorem delta_eq (zero : a.diag k = 0) (t : Tape (degree a.edges k)) :
    a.delta k t = (graph (update a.edges k t)).lap - schur (graph a.edges).lap k := by
  let A := (graph a.edges).lap
  have decomp : separate a.mat k =
      diagonal (Function.update a.diag k (a.pivot k)) + schur A k := by
    have row (j) : a.mat k j = A k j := by simp [A,Store.mat,system,diagonal_apply,zero]
    have col (i) : a.mat i k = A i k := by
      by_cases h : i = k
      · subst i; exact row _
      simp [A,Store.mat,system,h]
    ext i j
    by_cases h : i = k
    · subst i
      simp [separate,diagonal_apply,schur_zero (lap_network (graph a.edges)),A,Store.pivot_eq,eq_comm]
    simp only [separate,of_apply,ite_eq_right h,schur,Matrix.add_apply,diagonal_apply,
      Function.update_of_ne h,row,col]
    simp only [A,Store.mat,system,Matrix.add_apply,diagonal_apply]
    ring
  rw [Store.delta,decomp]
  change (diagonal _ + _) - (diagonal _ + _) = _
  exact add_sub_add_left_eq_sub _ _ _

theorem form_add (A B : Mat n) (x y : Vec n) :
    form (A+B) x y = form A x y + form B x y := by
  rw [form,add_mulVec,dotProduct_add]; rfl

theorem form_sub (A B : Mat n) (x y : Vec n) :
    form (A-B) x y = form A x y - form B x y := by
  rw [form,sub_mulVec,dotProduct_sub]; rfl

theorem polar {A : Mat n} (h : Network A) (x y : Vec n) :
    form A x y = (quad A (x+y) - quad A x - quad A y) * (1/2) := by
  have symm : Aᵀ = A := by ext i j; exact h.symm j i
  have eq : dotProduct y (A *ᵥ x) = dotProduct x (A *ᵥ y) := by
    rw [dotProduct_mulVec,← mulVec_transpose,symm,dotProduct_comm]
  simp only [quad,form,mulVec_add,add_dotProduct,dotProduct_add,eq]
  ring

theorem update_form_mean (L : Bag n) (k : Fin n) (x y : Vec n) :
    avg (weights L k) (fun t => form (graph (update L k t)).lap x y) =
      form (schur (graph L).lap k) x y := by
  have eq (v : Vec n) : avg (weights L k) (fun t => quad (graph (update L k t)).lap v) =
      quad (schur (graph L).lap k) v := update_mean L k v
  simp only [polar (lap_network _),polar (schur_network (lap_network _) k),mul_comm _ (1/2:ℝ)]
  rw [Moment.scale,Moment.sub,Moment.sub,eq,eq,eq]

theorem form_mean (zero : a.diag k = 0) (E : Mat n) (x y : Vec n) :
    avg (weights a.edges k) (fun t => form (E + a.delta k t) x y) = form E x y := by
  simp only [form_add,delta_eq zero,form_sub]
  rw [Moment.add,Moment.sub,update_form_mean,Moment.const (weights_pos _ _),
    Moment.const (weights_pos _ _),sub_self,add_zero]

def edgeForm (x y : Vec n) (e : Edge n) :=
  (x e.a - x e.b) * (e.w * (y e.a - y e.b))

theorem graph_form (L : Bag n) (x y : Vec n) :
    form (graph L).lap x y = (L.map (edgeForm x y)).sum := by
  rw [form,Graph.lap_apply,dotProduct_mulVec,vecMul_transpose,
    dotProduct,← Fin.sum_univ_fun_getElem]
  apply sum_congr rfl
  intro i _
  rw [Graph.incidence_apply]
  rfl

theorem form_variance (zero : a.diag k = 0) (E : Mat n) (x y : Vec n) :
    avg (weights a.edges k) (fun t => (form (E + a.delta k t) x y)^2) ≤
      (form E x y)^2 + avg (weights a.edges k)
        (fun t => ∑ i, (edgeForm x y (draw a.edges k (t i)))^2) := by
  let L := a.edges
  apply Moment.variance (weights_pos _ _) (fun p => edgeForm x y (draw L k p))
    (form E x y + form (graph (rest L k)).lap x y - form (schur (graph L).lap k) x y)
    _ _ _ (form_mean zero E x y)
  intro t
  simp only [form_add,delta_eq zero,form_sub,graph_form,update,batch,List.map_append,
    List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_apply,L]
  ring

end
end GraphAlgorithms.Elim
