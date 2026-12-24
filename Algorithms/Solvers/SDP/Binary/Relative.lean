import Algorithms.Solvers.SDP.Binary.Affine
import Algorithms.Solvers.SDP.Binary.Maximize
import Algorithms.Solvers.SDP.Theory.Relative

/-! Binary time and workspace of relative-interior optimization, including
the change of radius, transformation of the objective and full output. -/
namespace MatrixAlgorithms.SDP.Equations.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM SDP.Binary
open MatrixAlgorithms.Rational.Equations MatrixAlgorithms.Rational.Binary
open scoped RatTable Matrix

private def tableStretch (T : RatTable) : ℚ :=
  (1 + (T.rows.map fun r => dot r r).sum) / 2

private theorem tableStretch_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) :
    tableStretch (RowTable.ofMatrix (N A)) = stretch A := by
  simp [tableStretch,stretch,RowTable.ofMatrix,List.map_ofFn,List.sum_ofFn,Function.comp_def]

section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {m d : α → ℕ}
    {A : ∀ a, Matrix (Fin (m a)) (Fin (d a)) ℚ} {b : ∀ a, Fin (m a) → ℚ}
    {L : ∀ a, System (d a)} {B ρ ε : α → ℚ} {c : ∀ a, Fin (d a) → ℚ}

theorem stretch_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc) :
    ComputableInPolyTime (fun a => stretch (A a)) e encRat := by
  have ht : ComputableInPolyTime tableStretch RatTable.enc encRat := by polytime [tableStretch]
  exact (ht.comp (N_polyTime hA)).of_enc_eq fun a => congrArg _ (tableStretch_eq (A a)).symm

theorem maximize_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData))
    (hc : ComputableInPolyTime (fun a => List.ofFn (c a)) e (encList encRat))
    (hB : ComputableInPolyTime B e encRat) (hρ : ComputableInPolyTime ρ e encRat)
    (hε : ComputableInPolyTime ε e encRat) :
    ComputableInPolyTime
      (fun a => (Equations.maximize (A a) (b a) (L a) (c a) (B a) (ρ a) (ε a)).map List.ofFn)
      e (encSilentOption (encList encRat)) := by
  have ho : ComputableInPolyTime (fun a => List.ofFn (c a ᵥ* N (A a))) e (encList encRat) :=
    (vecMul_polyTime hc (N_polyTime hA)).of_enc_eq fun a =>
      congrArg _ (vecMul_ofMatrix (c a) (N (A a))).symm
  exact recover_polyTime hA hb
    (SDP.Binary.maximize_polyTime (k_polyTime hA) (system_polyTime hA hb hL) ho hB
      (ComputableInPolyTime.rat_div' hρ (stretch_polyTime hA)) hε)

theorem maximize_oracle_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData))
    (hB : ComputableInPolyTime B e encRat) (hρ : ComputableInPolyTime ρ e encRat)
    (hε : ComputableInPolyTime ε e encRat) :
    Ellipsoid.Binary.OraclePolyTime (d := d)
      (fun a c => Equations.maximize (A a) (b a) (L a) c (B a) (ρ a) (ε a)) e := by
  have hd : ComputableInPolyTime d e encUnary :=
    (show ComputableInPolyTime (fun t : RatTable => t.numCols) RatTable.enc encUnary
      by polytime).comp hA
  have fst := ComputableInPolyTime.fst e (encList encRat)
  apply Ellipsoid.Binary.OraclePolyTime.of_argument
  exact maximize_polyTime (m := fun p => m p.1) (d := fun p => d p.1)
    (A := fun p => A p.1) (b := fun p => b p.1) (L := fun p => L p.1)
    (c := Ellipsoid.Binary.argument d)
    (hA.comp fst) (hb.comp fst) (hL.comp fst) (Ellipsoid.Binary.argument_polyTime hd)
    (hB.comp fst) (hρ.comp fst) (hε.comp fst)

end Complexity

theorem encoded_maximize_polyTime :
    Ellipsoid.Binary.OraclePolyTime (d := fun x : Instance × ℚ × ℚ × ℚ => x.1.d)
      (fun x c => Equations.maximize x.1.matrix x.1.rhs x.1.inequalities c x.2.1 x.2.2.1 x.2.2.2)
      (encProd encInstance (encProd encRat (encProd encRat encRat))) := by
  have fst := ComputableInPolyTime.fst encInstance (encProd encRat (encProd encRat encRat))
  exact maximize_oracle_polyTime (α := Instance × ℚ × ℚ × ℚ)
    (e := encProd encInstance (encProd encRat (encProd encRat encRat)))
    (m := fun x => x.1.m) (d := fun x => x.1.d) (A := fun x => x.1.matrix)
    (b := fun x => x.1.rhs) (L := fun x => x.1.inequalities)
    (B := fun x => x.2.1) (ρ := fun x => x.2.2.1) (ε := fun x => x.2.2.2)
    (matrix_polyTime.comp fst) (rhs_polyTime.comp fst) (inequalities_polyTime.comp fst)
    (by polytime) (by polytime) (by polytime)

end MatrixAlgorithms.SDP.Equations.Binary
