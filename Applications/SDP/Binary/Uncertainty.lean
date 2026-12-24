import Applications.SDP.Theory.Uncertainty
import Algorithms.Solvers.Ellipsoid.Binary.Maximize

/-! The implementation reads a rectangular rational table and the
parameters in binary. One query uses two matrix-vector products, with
no enumeration over sign patterns. -/
namespace MatrixAlgorithms.SDP.Uncertainty.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM Ellipsoid Ellipsoid.Binary
  MatrixAlgorithms.Rational.Binary
open scoped RatTable Matrix

def pick (v : List ℚ) := v.map fun q => if 0 ≤ q then (1:ℚ) else -1

def query (M : RatTable) (a : ℚ) (x : List ℚ) : Option (List ℚ) :=
  let y := vecMul (pick (mulVec M x)) M
  let z := subScaled y (-a) (pick x)
  if MatrixAlgorithms.Rational.Binary.dot z x ≤ 1 then none else some z

def weight (M : RatTable) (a : ℚ) :=
  1 + a*M.numCols + (M.rows.map fun row => (row.map fun q => |q|).sum).sum

variable {m d : ℕ}

theorem pick_ofFn (v : Fin d → ℚ) :
    pick (List.ofFn v) = List.ofFn (signs (Uncertainty.select v)) := by
  rw [pick,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => by simp [signs,Uncertainty.select])

theorem query_eq (A : Matrix (Fin m) (Fin d) ℚ) (a : ℚ) (x : Fin d → ℚ) :
    query (RowTable.ofMatrix A) a (List.ofFn x) =
      (oracle A a x).map List.ofFn := by
  have h : signs (Uncertainty.select (A *ᵥ x)) ᵥ* A - (-a) • signs (Uncertainty.select x) =
      Uncertainty.direction A a x := by
    rw [neg_smul,sub_neg_eq_add,add_comm]
    rfl
  simp only [query,mulVec_ofMatrix,pick_ofFn,vecMul_ofMatrix,subScaled_ofFn,h,
    dot_ofFn,oracle]
  split <;> rfl

theorem weight_eq (A : Matrix (Fin m) (Fin d) ℚ) (a : ℚ) :
    weight (RowTable.ofMatrix A) a = width A a := by
  simp [weight,width,RowTable.ofMatrix,List.map_ofFn,List.sum_ofFn,Function.comp_def]

attribute [local irreducible] encRat RatTable.enc

variable {ι : Type} {e : ι ↪ List Bool} {r n : ι → ℕ}
  {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ} {a ε : ι → ℚ}

@[local fun_prop] private theorem pick_polyTime :
    ComputableInPolyTime pick (encList encRat) (encList encRat) := by polytime [pick]

private theorem query_polyTime {M : ι → RatTable} {x : ι → List ℚ}
    (hM : ComputableInPolyTime M e RatTable.enc)
    (ha : ComputableInPolyTime a e encRat)
    (hx : ComputableInPolyTime x e (encList encRat)) :
    ComputableInPolyTime (fun i => query (M i) (a i) (x i)) e (encSilentOption (encList encRat)) := by
  have hy := vecMul_polyTime (pick_polyTime.comp (mulVec_polyTime hM hx)) hM
  have hz := subScaled_polyTime hy (ComputableInPolyTime.rat_neg.comp ha) (pick_polyTime.comp hx)
  have hd := dot_polyTime hz hx
  polytime [query]

theorem oracle_polyTime
    (hA : ComputableInPolyTime (fun i => RowTable.ofMatrix (A i)) e RatTable.enc)
    (ha : ComputableInPolyTime a e encRat) :
    OraclePolyTime (d := n) (fun i => oracle (A i) (a i)) e := by
  refine ⟨fun i => query (RowTable.ofMatrix (A i)) (a i),?_,fun _ _ => query_eq _ _ _⟩
  have hf := ComputableInPolyTime.fst e (encList encRat)
  exact query_polyTime (hA.comp hf) (ha.comp hf) (.snd _ _)

theorem width_polyTime
    (hA : ComputableInPolyTime (fun i => RowTable.ofMatrix (A i)) e RatTable.enc)
    (ha : ComputableInPolyTime a e encRat) :
    ComputableInPolyTime (fun i => width (A i) (a i)) e encRat := by
  have h : ComputableInPolyTime (fun i => weight (RowTable.ofMatrix (A i)) (a i))
      e encRat := by polytime [weight]
  exact h.of_enc_eq fun i => congrArg _ (weight_eq (A i) (a i)).symm

theorem solve_polyTime
    (hA : ComputableInPolyTime (fun i => RowTable.ofMatrix (A i)) e RatTable.enc)
    (ha : ComputableInPolyTime a e encRat) (he : ComputableInPolyTime ε e encRat) :
    OraclePolyTime (d := n) (fun i p => Uncertainty.solve (A i) (a i) p (ε i)) e := by
  have hn : ComputableInPolyTime n e encUnary := by
    change ComputableInPolyTime (fun i => (RowTable.ofMatrix (A i)).numCols) e encUnary
    polytime
  have hw := width_polyTime hA ha
  exact (oracle_polyTime hA ha).maximize hn
    (show ComputableInPolyTime (fun i => (a i)⁻¹) e encRat by polytime)
    (show ComputableInPolyTime (fun i => (width (A i) (a i))⁻¹) e encRat by polytime) he

/-- One algorithm across dimensions. The table's declared column count
gives the objective dimension. Missing entries are zero and extra entries
outside the declared rectangle are ignored. -/
theorem encoded_solve_polyTime :
    OraclePolyTime (d := fun p : RatTable × ℚ × ℚ => p.1.numCols)
      (fun p c => Uncertainty.solve p.1.toMatrix p.2.1 c p.2.2)
      (encProd RatTable.enc (encProd encRat encRat)) := by
  have table : ComputableInPolyTime (fun M : RatTable =>
      RowTable.tabulate M.numRows M.numCols M.entry) RatTable.enc RatTable.enc := by polytime
  have canonical : ComputableInPolyTime (fun M : RatTable =>
      RowTable.ofMatrix M.toMatrix) RatTable.enc RatTable.enc :=
    table.of_enc_eq fun M => congrArg _ (tabulate_ofMatrix M.entry M.toMatrix (fun _ _ => rfl)).symm
  exact solve_polyTime (ι := RatTable × ℚ × ℚ) (r := fun p => p.1.numRows)
    (n := fun p => p.1.numCols) (A := fun p => p.1.toMatrix)
    (a := fun p => p.2.1) (ε := fun p => p.2.2)
    (canonical.comp (.fst _ _)) (by polytime) (by polytime)

end MatrixAlgorithms.SDP.Uncertainty.Binary
