import Algorithms.Solvers.SDP.Binary.Equations
import Algorithms.Solvers.SDP.Binary.Find

/-!
# Polynomial-time search under rational affine equations

The input tape carries the equation matrix, right-hand side, inequality
blocks and rational bounds. Its matrix header determines both dimensions.
The output dimension is the original number of variables.
-/
namespace MatrixAlgorithms.SDP.Equations.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM SDP.Binary
open MatrixAlgorithms.Rational.Equations
open scoped RatTable LinearSystemInput

section Family
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {m d : α → ℕ}
    {A : ∀ a, Matrix (Fin (m a)) (Fin (d a)) ℚ} {b : ∀ a, Fin (m a) → ℚ}
    {L : ∀ a, System (d a)} {B r : α → ℚ}

private theorem recover_comp {T : α → RatTable} {v : α → List ℚ} {x : α → Option (List ℚ)}
    {ok : α → Bool} (hT : ComputableInPolyTime T e RatTable.enc)
    (hv : ComputableInPolyTime v e (encList encRat))
    (hx : ComputableInPolyTime x e (encSilentOption (encList encRat)))
    (hok : ComputableInPolyTime ok e encBool) :
    ComputableInPolyTime (fun a => if ok a then
      (x a).map (Rational.Equations.Binary.lift (T a) (v a)) else none)
      e (encSilentOption (encList encRat)) := by polytime

/-- Apply a reduced solver, check consistency, and lift any output. -/
theorem recover_polyTime {f : ∀ a, Option (Fin (k (A a)) → ℚ)}
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hf : ComputableInPolyTime (fun a => (f a).map List.ofFn) e (encSilentOption (encList encRat))) :
    ComputableInPolyTime
      (fun a => (if consistent (A a) (b a) then (f a).map (lift (A a) (b a)) else none).map List.ofFn)
      e (encSilentOption (encList encRat)) := by
  have hc := consistent_polyTime hA hb
  have aux := recover_comp hA hb hf hc
  apply aux.of_enc_eq
  intro a
  cases f a <;> simp [Rational.Equations.Binary.lift_eq]

theorem find_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData))
    (hB : ComputableInPolyTime B e encRat) (hr : ComputableInPolyTime r e encRat) :
    ComputableInPolyTime (fun a => (Equations.find (A a) (b a) (L a) (B a) (r a)).map List.ofFn)
      e (encSilentOption (encList encRat)) :=
  recover_polyTime hA hb
    (SDP.Binary.find_polyTime (k_polyTime hA) (system_polyTime hA hb hL) hB hr)

end Family

structure Instance where
  m : ℕ
  d : ℕ
  matrix : Matrix (Fin m) (Fin d) ℚ
  rhs : Fin m → ℚ
  inequalities : System d

def fields : Instance ↪ LinearSystemInput × List Data where
  toFun p := (⟨RowTable.ofMatrix p.matrix,List.ofFn p.rhs⟩,blocks p.inequalities)
  inj' := by
    rintro ⟨m,d,A,b,L⟩ ⟨m',d',A',b',L'⟩ h
    have hm : m = m' := congrArg (fun p => p.1.matrix.numRows) h
    have hd : d = d' := congrArg (fun p => p.1.matrix.numCols) h
    subst m' d'
    have hA : A = A' := by
      ext i j
      simpa using congrArg (fun T : RatTable => T.entry i.val j.val) (congrArg (fun p => p.1.matrix) h)
    have hb : b = b' := List.ofFn_injective (congrArg (fun p => p.1.rhs) h)
    have hL : L = L' := blocks_injective (congrArg Prod.snd h)
    subst A' b' L'
    rfl

def encInstance := fields.trans (encProd LinearSystemInput.enc (encList encData))

theorem fields_polyTime :
    ComputableInPolyTime (fun a : Instance =>
      (LinearSystemInput.mk (RowTable.ofMatrix a.matrix) (List.ofFn a.rhs),blocks a.inequalities))
      encInstance (encProd LinearSystemInput.enc (encList encData)) := by
  have hi : ComputableInPolyTime (fun p : Instance => p) encInstance encInstance := .id'
  exact hi.of_enc_eq fun _ => rfl


theorem matrix_polyTime :
    ComputableInPolyTime (fun p : Instance => RowTable.ofMatrix p.matrix) encInstance RatTable.enc :=
  (show ComputableInPolyTime (fun x : LinearSystemInput => x.matrix)
    LinearSystemInput.enc RatTable.enc by polytime).comp
      ((ComputableInPolyTime.fst _ _).comp fields_polyTime)

theorem rhs_polyTime :
    ComputableInPolyTime (fun p : Instance => List.ofFn p.rhs) encInstance (encList encRat) :=
  (show ComputableInPolyTime (fun x : LinearSystemInput => x.rhs)
    LinearSystemInput.enc (encList encRat) by polytime).comp
      ((ComputableInPolyTime.fst _ _).comp fields_polyTime)

theorem inequalities_polyTime :
    ComputableInPolyTime (fun p : Instance => blocks p.inequalities) encInstance
      (encList encData) :=
  (ComputableInPolyTime.snd _ _).comp fields_polyTime

theorem encoded_find_polyTime :
    ComputableInPolyTime
      (fun x : Instance × ℚ × ℚ =>
        (Equations.find x.1.matrix x.1.rhs x.1.inequalities x.2.1 x.2.2).map List.ofFn)
      (encProd encInstance (encProd encRat encRat)) (encSilentOption (encList encRat)) := by
  have fst := ComputableInPolyTime.fst encInstance (encProd encRat encRat)
  exact find_polyTime (α := Instance × ℚ × ℚ) (e := encProd encInstance (encProd encRat encRat))
    (m := fun x => x.1.m) (d := fun x => x.1.d) (A := fun x => x.1.matrix)
    (b := fun x => x.1.rhs) (L := fun x => x.1.inequalities)
    (B := fun x => x.2.1) (r := fun x => x.2.2)
    (matrix_polyTime.comp fst) (rhs_polyTime.comp fst) (inequalities_polyTime.comp fst)
    (by polytime) (by polytime)

end MatrixAlgorithms.SDP.Equations.Binary
