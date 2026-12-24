import Algorithms.Solvers.SDP.Binary.Encoding
import Algorithms.Matrix.Separation.Binary.Work
import Algorithms.Solvers.Ellipsoid.Binary.Solve

/-!
# Binary separation oracle for systems of rational matrix inequalities

The transducer evaluates each affine block entrywise, runs the exact PSD
separator, and maps its witness to a cut in variable space. It selects the
first violated block in input order. The time and space bounds include the
full center, rational arithmetic, block scan and all cut coordinates.
-/
namespace MatrixAlgorithms.SDP.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
open scoped RatTable Matrix
variable {d n : ℕ}

def eval (P : Data) (x : List ℚ) : RatTable :=
  RowTable.tabulate P.1.numRows P.1.numCols fun i j =>
    P.1.entry i j + dot x (P.2.map fun A => A.entry i j)

def cut (P : Data) (v : List ℚ) : List ℚ :=
  P.2.map fun A => -(dot v (mulVec A v))

def pencilOracle (P : Data) (x : List ℚ) : Option (List ℚ) :=
  (PSD.Binary.search (eval P x)).map (cut P)

def oracle (L : List Data) (x : List ℚ) : Option (List ℚ) :=
  L.findSome? fun P => pencilOracle P x

theorem eval_eq (P : Pencil d n) (x : Fin d → ℚ) :
    eval (pack P) (List.ofFn x) = RowTable.ofMatrix (P.eval x) := by
  unfold eval pack
  rw [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix]
  apply tabulate_ofMatrix
  intro i j
  simp [List.map_ofFn,Function.comp_def,Pencil.eval,Matrix.sum_apply,dotProduct]

theorem cut_eq (P : Pencil d n) (v : Fin n → ℚ) :
    cut (pack P) (List.ofFn v) = List.ofFn (P.cut v) := by
  simp [pack,cut,List.map_ofFn,Function.comp_def,Pencil.cut]
  rfl

theorem pencilOracle_eq (P : Pencil d n) (x : Fin d → ℚ) :
    pencilOracle (pack P) (List.ofFn x) = (P.oracle x).map List.ofFn := by
  rw [pencilOracle,eval_eq,PSD.Binary.search_ofMatrix _ (P.eval_symm x),Pencil.oracle]
  cases PSD.separate (P.eval x) <;> simp [cut_eq]

theorem oracle_eq (L : System d) (x : Fin d → ℚ) :
    oracle (blocks L) (List.ofFn x) = (System.oracle L x).map List.ofFn := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    unfold blocks oracle System.oracle at ih ⊢
    cases e : B.pencil.oracle x <;> simp [block,pencilOracle_eq,e,ih]

section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {P : α → Data} {x : α → List ℚ}

@[fun_prop] theorem eval_polyTime (hp : ComputableInPolyTime P e encData)
    (hx : ComputableInPolyTime x e (encList encRat)) :
    ComputableInPolyTime (fun a => eval (P a) (x a)) e RatTable.enc := by
  unfold encData at hp
  polytime [eval]

@[fun_prop] theorem cut_polyTime (hp : ComputableInPolyTime P e encData)
    (hx : ComputableInPolyTime x e (encList encRat)) :
    ComputableInPolyTime (fun a => cut (P a) (x a)) e (encList encRat) := by
  unfold encData at hp
  polytime [cut]

@[fun_prop] theorem pencilOracle_comp (hp : ComputableInPolyTime P e encData)
    (hx : ComputableInPolyTime x e (encList encRat)) :
    ComputableInPolyTime (fun a => pencilOracle (P a) (x a)) e (encSilentOption (encList encRat)) := by
  polytime [pencilOracle]

private theorem findSome_eq {β γ : Type} (L : List β) (f : β → Option γ) :
    L.findSome? f = (L.find? fun b => (f b).isSome).elim none f := by
  induction L with
  | nil => rfl
  | cons b L ih => cases h : f b <;> simp [h,ih]

@[fun_prop] theorem oracle_comp {L : α → List Data}
    (hL : ComputableInPolyTime L e (encList encData))
    (hx : ComputableInPolyTime x e (encList encRat)) :
    ComputableInPolyTime (fun a => oracle (L a) (x a)) e (encSilentOption (encList encRat)) := by
  simp only [oracle,findSome_eq]
  polytime

end Complexity


/-- A polynomial-time source of individual packed blocks suffices.
All dimensions can depend on the instance. -/
theorem pencilOracle_polyTime {α : Type} {e : α ↪ List Bool} {d n : α → ℕ}
    {P : ∀ a, Pencil (d a) (n a)}
    (hP : ComputableInPolyTime (fun a => pack (P a)) e encData) :
    Ellipsoid.Binary.OraclePolyTime (d := d) (fun a => (P a).oracle) e := by
  refine ⟨fun a => pencilOracle (pack (P a)), ?_, fun a => pencilOracle_eq (P a)⟩
  exact pencilOracle_comp (hP.comp (.fst _ _)) (.snd _ _)

/-- A block list computed by a reduction can be queried directly, without
first materializing a separate SDP instance or its dimension field. -/
theorem oracle_polyTime {α : Type} {e : α ↪ List Bool} {d : α → ℕ}
    {L : ∀ a, System (d a)}
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData)) :
    Ellipsoid.Binary.OraclePolyTime (d := d) (fun a => System.oracle (L a)) e := by
  refine ⟨fun a => oracle (blocks (L a)), ?_, fun a => oracle_eq (L a)⟩
  exact oracle_comp (hL.comp (.fst _ _)) (.snd _ _)

theorem encoded_oracle_polyTime :
    Ellipsoid.Binary.OraclePolyTime (d := fun a : Input => a.1)
      (fun a => System.oracle a.2) enc :=
  oracle_polyTime (d := fun a : Input => a.1) (L := fun a => a.2) blocks_polyTime

end MatrixAlgorithms.SDP.Binary
