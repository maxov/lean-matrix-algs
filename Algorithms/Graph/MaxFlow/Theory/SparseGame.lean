import Algorithms.Graph.MaxFlow.Theory.Accelerated
import Algorithms.Graph.FairFlow.Theory.LevelTests
import Algorithms.Matrix.Sparse.Theory.Groups

/-! A sparse table for the saddle operator and the absolute-value
operator used by the prox steps. Both tables are independent of the
requested threshold and the terminals. Each edge contributes four
records per partition, including explicit zeros for loops and labels
that coincide. Hence taking absolute values of the stored coefficients
is valid even when two coordinates coincide. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open Finset MatrixAlgorithms Matrix

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (ps : List (V → V))

abbrev Signed (ps : List (V → V)) := (Fin ps.length × V) × Bool
abbrev Slot (E : Type) (ps : List (V → V)) := E × Fin ps.length × Bool × Bool

omit [DecidableEq V] [Fintype V] in
theorem records : Fintype.card (Slot E ps) = 4 * ps.length * Fintype.card E := by
  simp only [Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

omit [Fintype V] in
/-- Only nonzero crossing capacities can have a nonzero coefficient. -/
theorem coefficient_fixed {I : Type} (C : I → Finset V) (q : ℝ) (e : E) (j : I × Bool) :
    coefficient G C q e j = coefficient G C 0 e j := by
  unfold coefficient scale
  split
  next h =>
    have a : |G.cross (C j.1) e| * G.cap e ≤ G.cut (C j.1) :=
      single_le_sum (s := univ) (f := fun i => |G.cross (C j.1) i| * G.cap i)
        (fun i _ => mul_nonneg (abs_nonneg _) (G.nonneg _)) (mem_univ _)
    have z : G.cross (C j.1) e * G.cap e = 0 := by
      apply abs_nonpos_iff.mp
      rw [abs_mul,abs_of_nonneg (G.nonneg _)]
      exact a.trans h.le
    simp [z]
  rfl

def signedTest (u : Slot E ps) : Signed ps :=
  let i := u.2.1
  let v := if u.2.2.2 then G.src u.1 else G.dst u.1
  ((i,ps.get i v),u.2.2.1)

def transform (magnitude : Bool) (x : ℝ) := if magnitude then |x| else x

def table (magnitude : Bool) :
    COO (Fintype.card E) (Fintype.card (Signed ps)) (Fintype.card (Slot E ps)) where
  row i := Fintype.equivFin E ((Fintype.equivFin (Slot E ps)).symm i).1
  col i := Fintype.equivFin _ (signedTest G ps ((Fintype.equivFin _).symm i))
  value i :=
    let u := (Fintype.equivFin (Slot E ps)).symm i
    transform magnitude (coefficient G (testsAt ps) 0 u.1 (signedTest G ps u))

theorem table_entry (magnitude : Bool) (q : ℝ) (e : E) (j : Signed ps) :
    (table G ps magnitude).matrix (Fintype.equivFin E e) (Fintype.equivFin _ j) =
      transform magnitude (coefficient G (testsAt ps) q e j) := by
  rw [coefficient_fixed,COO.matrix,Matrix.of_apply,← (Fintype.equivFin (Slot E ps)).sum_comp]
  obtain ⟨⟨k,v⟩,s⟩ := j
  simp only [table,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,signedTest,Prod.mk.injEq,
    Fintype.sum_prod_type]
  rw [sum_eq_single e]
  · rw [sum_eq_single k]
    · rw [sum_eq_single s]
      · rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true,ite_false,ite_true]
        by_cases a : v = ps.get k (G.src e) <;> by_cases b : v = ps.get k (G.dst e)
        · simp [← a,← b,coefficient,testsAt,cross,block,transform,-List.get_eq_getElem]
        · simp [b,← a,-List.get_eq_getElem]
        · simp [a,← b,-List.get_eq_getElem]
        · simp [a,b,Ne.symm a,Ne.symm b,coefficient,testsAt,cross,block,transform,
            -List.get_eq_getElem]
      · intro x _ h
        simp [h.symm]
      simp
    · intro x _ h
      simp [h.symm]
    simp
  · intro x _ h
    simp [h.symm]
  simp

theorem weight (q : ℝ) (y : Signed ps → ℝ) :
    (table G ps true).matrix *ᵥ COO.flatten y =
      COO.flatten (RAMLib.BoxSimplex.weight (coefficient G (testsAt ps) q) y) := by
  funext i
  obtain ⟨e,rfl⟩ := (Fintype.equivFin E).surjective i
  rw [mulVec,dotProduct,← (Fintype.equivFin (Signed ps)).sum_comp,COO.flatten_at]
  simp only [table_entry G ps true q,COO.flatten_at,transform,ite_true,RAMLib.BoxSimplex.weight]

theorem energy (q : ℝ) (x : E → ℝ) :
    (table G ps true).matrixᵀ *ᵥ COO.flatten (fun e => x e^2) =
      COO.flatten (RAMLib.BoxSimplex.energy (coefficient G (testsAt ps) q) x) := by
  funext i
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (Signed ps)).surjective i
  rw [mulVec,dotProduct,← (Fintype.equivFin E).sum_comp,COO.flatten_at]
  simp only [Matrix.transpose_apply,table_entry G ps true q,COO.flatten_at,transform,ite_true,
    RAMLib.BoxSimplex.energy]

theorem gradient (s t : V) (q : ℝ) (z : RAMLib.BoxSimplex.Point E (Signed ps)) :
    let b := offset G (testsAt ps) s t q
    let g := RAMLib.BoxSimplex.gradient (coefficient G (testsAt ps) q) b 0 z
    (table G ps false).matrix *ᵥ COO.flatten z.y = COO.flatten g.x ∧
      -(COO.flatten b + (table G ps false).matrixᵀ *ᵥ COO.flatten z.x) = COO.flatten g.y := by
  intro b g
  constructor
  · funext i
    obtain ⟨e,rfl⟩ := (Fintype.equivFin E).surjective i
    rw [mulVec,dotProduct,← (Fintype.equivFin (Signed ps)).sum_comp,COO.flatten_at]
    simp only [table_entry G ps false q,COO.flatten_at,transform,Bool.false_eq_true,ite_false,
      g,RAMLib.BoxSimplex.gradient,Pi.zero_apply,zero_add]
  funext i
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (Signed ps)).surjective i
  rw [Pi.neg_apply,Pi.add_apply,mulVec,dotProduct,← (Fintype.equivFin E).sum_comp,COO.flatten_at]
  simp only [Matrix.transpose_apply,table_entry G ps false q,COO.flatten_at,transform,
    Bool.false_eq_true,ite_false,g,RAMLib.BoxSimplex.gradient,Pi.neg_apply,RAMLib.BoxSimplex.score,
    mul_comm (z.x _)]

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
