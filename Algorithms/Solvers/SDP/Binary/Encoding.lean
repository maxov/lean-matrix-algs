import Algorithms.Solvers.SDP.Theory.Separation
import Algorithms.Matrix.Rational.Binary

/-!
# Binary encoding of affine linear matrix inequalities

A block stores its base and its ordered coefficient list as row tables.
The table headers determine each block order. The shared variable count
is stored separately so the empty family retains its dimension.
-/
namespace MatrixAlgorithms.SDP.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable
variable {d n : ℕ}

abbrev Data := RatTable × List RatTable
abbrev encData := encProd RatTable.enc (encList RatTable.enc)

def pack (P : Pencil d n) : Data :=
  (RowTable.ofMatrix P.base,List.ofFn fun i => RowTable.ofMatrix (P.coeff i))

def block (B : Constraint d) : Data := pack B.pencil

def blocks (L : System d) : List Data := L.map block

private theorem matrix_injective {m : ℕ} :
    Function.Injective (fun A : Matrix (Fin m) (Fin n) ℚ => RowTable.ofMatrix A) := by
  intro A B h
  ext i j
  simpa using congrArg (fun T : RatTable => T.entry i.val j.val) h

theorem pack_injective : Function.Injective (@pack d n) := by
  rintro ⟨A,f,_,_⟩ ⟨B,g,_,_⟩ h
  obtain ⟨hA,hf⟩ := Prod.mk.inj h
  have hfg : f = g := funext fun i => matrix_injective (congrFun (List.ofFn_injective hf) i)
  have hAB : A = B := matrix_injective hA
  subst B g
  rfl

theorem block_injective : Function.Injective (@block d) := by
  rintro ⟨n,P⟩ ⟨m,Q⟩ h
  have e : n = m := congrArg (fun T : Data => T.1.numRows) h
  subst m
  cases pack_injective h
  rfl

theorem blocks_injective : Function.Injective (@blocks d) :=
  List.map_injective_iff.mpr block_injective

abbrev Input := Σ d : ℕ, System d

def raw : Input ↪ ℕ × List Data where
  toFun p := (p.1,blocks p.2)
  inj' := by
    rintro ⟨d,L⟩ ⟨e,S⟩ h
    have hd : d = e := congrArg Prod.fst h
    subst e
    cases blocks_injective (congrArg Prod.snd h)
    rfl

def enc : Input ↪ List Bool := raw.trans (encProd encUnary (encList encData))

theorem fields_polyTime :
    ComputableInPolyTime (fun p : Input => (p.1,blocks p.2)) enc
      (encProd encUnary (encList encData)) := by
  have hi : ComputableInPolyTime (fun p : Input => p) enc enc := .id'
  exact hi.of_enc_eq fun _ => rfl

theorem dim_polyTime :
    ComputableInPolyTime (fun p : Input => p.1) enc encUnary :=
  (ComputableInPolyTime.fst _ _).comp fields_polyTime

theorem blocks_polyTime :
    ComputableInPolyTime (fun p : Input => blocks p.2) enc (encList encData) :=
  (ComputableInPolyTime.snd _ _).comp fields_polyTime

end MatrixAlgorithms.SDP.Binary
