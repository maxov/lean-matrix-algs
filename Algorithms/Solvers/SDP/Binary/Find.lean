import Algorithms.Solvers.SDP.Binary.Oracle
import Algorithms.Solvers.SDP.Theory.Find
import Computation.Bits.Rational

/-! Binary complexity of feasibility search. The iteration budget is
computed from the supplied binary bounds and the actual coefficients of
the affine blocks. No condition estimate is supplied as a unary input. -/
namespace MatrixAlgorithms.SDP.Binary

open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

def tableMass (A : RatTable) : ℚ :=
  (A.rows.map fun row => (row.map fun q => |q|).sum).sum

def coefficientMass (P : Data) : ℚ := (P.2.map tableMass).sum

def totalWeight (L : List Data) : ℚ := 1 + (L.map coefficientMass).sum

@[simp] theorem tableMass_eq {n : ℕ} (A : Block n ℚ) :
    tableMass (RowTable.ofMatrix A) = mass A := by
  simp [tableMass, RowTable.ofMatrix, List.map_ofFn, List.sum_ofFn, Function.comp_def, mass]

@[simp] theorem coefficientMass_eq {d n : ℕ} (P : Pencil d n) :
    coefficientMass (pack P) = P.weight := by
  simp [coefficientMass, pack, List.map_ofFn, List.sum_ofFn, Function.comp_def, Pencil.weight]

@[simp] theorem totalWeight_eq {d : ℕ} (L : System d) :
    totalWeight (blocks L) = System.weight L := by
  simp [totalWeight, blocks, block, Function.comp_def, System.weight]

section Complexity
attribute [local irreducible] encRat RatTable.enc
variable {α : Type} {e : α ↪ List Bool} {d n : α → ℕ}
  {L : ∀ x, System (d x)} {B r : α → ℚ}

@[fun_prop] theorem tableMass_polyTime : ComputableInPolyTime tableMass RatTable.enc encRat := by
  polytime [tableMass]

@[fun_prop] theorem coefficientMass_polyTime :
    ComputableInPolyTime coefficientMass encData encRat := by
  polytime [coefficientMass]

@[fun_prop] theorem totalWeight_polyTime :
    ComputableInPolyTime totalWeight (encList encData) encRat := by
  polytime [totalWeight]

@[fun_prop] theorem mass_polyTime {A : ∀ x, Block (n x) ℚ}
    (hA : ComputableInPolyTime (fun x => RowTable.ofMatrix (A x)) e RatTable.enc) :
    ComputableInPolyTime (fun x => mass (A x)) e encRat :=
  (tableMass_polyTime.comp hA).of_enc_eq fun x => congrArg encRat (tableMass_eq (A x)).symm

@[fun_prop] theorem pencilWeight_polyTime {P : ∀ x, Pencil (d x) (n x)}
    (hP : ComputableInPolyTime (fun x => pack (P x)) e encData) :
    ComputableInPolyTime (fun x => (P x).weight) e encRat :=
  (coefficientMass_polyTime.comp hP).of_enc_eq fun x => congrArg encRat (coefficientMass_eq (P x)).symm

@[fun_prop] theorem weight_polyTime
    (hL : ComputableInPolyTime (fun x => blocks (L x)) e (encList encData)) :
    ComputableInPolyTime (fun x => System.weight (L x)) e encRat :=
  (totalWeight_polyTime.comp hL).of_enc_eq fun x => congrArg encRat (totalWeight_eq (L x)).symm

@[fun_prop] theorem scaleBits_polyTime
    (hB : ComputableInPolyTime B e encRat) (hr : ComputableInPolyTime r e encRat) :
    ComputableInPolyTime (fun x => scaleBits (B x) (r x)) e encUnary := by
  polytime [scaleBits]

@[fun_prop] theorem outer_polyTime
    (hd : ComputableInPolyTime d e encUnary)
    (hB : ComputableInPolyTime B e encRat) (hr : ComputableInPolyTime r e encRat) :
    ComputableInPolyTime (fun x => System.outer (d x) (B x) (r x)) e encRat := by
  polytime [System.outer]

/-- A reduction can compute its blocks and bounds from an arbitrary input
and then call the feasibility solver on one uniform machine. -/
theorem find_polyTime (hd : ComputableInPolyTime d e encUnary)
    (hL : ComputableInPolyTime (fun x => blocks (L x)) e (encList encData))
    (hB : ComputableInPolyTime B e encRat) (hr : ComputableInPolyTime r e encRat) :
    ComputableInPolyTime
      (fun x => (System.find (L x) (B x) (r x)).map List.ofFn)
      e (encSilentOption (encList encRat)) := by
  have hρ := ComputableInPolyTime.rat_div' hr (weight_polyTime hL)
  have hR := outer_polyTime hd hB hρ
  have hb := scaleBits_polyTime hR hρ
  have hN := Ellipsoid.Binary.iterations_polyTime hd hb
  exact Ellipsoid.Binary.solve_polyTime hd hR
    (ComputableInPolyTime.unary_add' hN (.const 1)) (oracle_polyTime hL)

end Complexity

/-- Standalone feasibility with the system and both bounds on the input tape. -/
theorem encoded_find_polyTime :
    ComputableInPolyTime
      (fun x : Input × ℚ × ℚ => (System.find x.1.2 x.2.1 x.2.2).map List.ofFn)
      (encProd enc (encProd encRat encRat)) (encSilentOption (encList encRat)) := by
  have hf := ComputableInPolyTime.fst enc (encProd encRat encRat)
  exact find_polyTime (α := Input × ℚ × ℚ) (e := encProd enc (encProd encRat encRat))
    (d := fun x => x.1.1) (L := fun x => x.1.2) (B := fun x => x.2.1) (r := fun x => x.2.2)
    (dim_polyTime.comp hf) (blocks_polyTime.comp hf) (by polytime) (by polytime)

end MatrixAlgorithms.SDP.Binary
