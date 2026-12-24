import Algorithms.Solvers.SDP.Theory.Equations
import Algorithms.Solvers.SDP.Binary.Encoding
import Algorithms.Matrix.Rational.Binary.Equations

/-!
# Bit cost of eliminating affine equations from objectives and blocks

The offset and kernel matrix are computed by binary rational elimination.
Substitution acts on each matrix entry as an affine scalar form. It is
defined on arbitrary input tables and lists, with correctness on canonical
encodings. Variable dimensions are read from the equation matrix.
-/
namespace MatrixAlgorithms.SDP.Equations.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM SDP.Binary
open MatrixAlgorithms.Rational.Binary MatrixAlgorithms.Rational.Equations
open scoped RatTable Matrix

def form (M : RatTable) (p : List ℚ) (f : ℚ × List ℚ) : ℚ × List ℚ :=
  (f.1 + dot f.2 p,vecMul f.2 M)

def entry (P : Data) (i j : ℕ) : ℚ × List ℚ :=
  (P.1.entry i j,P.2.map fun C => C.entry i j)

def pencil (M : RatTable) (p : List ℚ) (P : Data) : Data :=
  (RowTable.tabulate P.1.numRows P.1.numCols fun i j => (form M p (entry P i j)).1,
   (List.range M.numCols).map fun l =>
     RowTable.tabulate P.1.numRows P.1.numCols fun i j =>
       (form M p (entry P i j)).2.getD l 0)

def system (T : RatTable) (b : List ℚ) (L : List Data) : List Data :=
  let M := Rational.Equations.Binary.N T
  let p := Rational.Equations.Binary.offset T b
  L.map (pencil M p)

section Correctness

variable {m d n : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)

theorem form_eq (f : Form d) :
    form (RowTable.ofMatrix (N A)) (List.ofFn (offset A b)) (f.1,List.ofFn f.2) =
      ((Equations.form A b f).1,List.ofFn (Equations.form A b f).2) := by
  simp [form,Equations.form]

theorem entry_eq (P : Pencil d n) (i j : Fin n) :
    entry (pack P) i.val j.val =
      ((Equations.entry P i j).1,List.ofFn (Equations.entry P i j).2) := by
  simp [entry,pack,Equations.entry,List.map_ofFn,Function.comp_def]

theorem pencil_eq (P : Pencil d n) :
    pencil (RowTable.ofMatrix (N A)) (List.ofFn (offset A b)) (pack P) =
      pack (Equations.pencil A b P) := by
  apply Prod.ext
  · apply tabulate_ofMatrix
    intro i j
    rw [entry_eq,form_eq]
    rfl
  · simp only [pencil,RowTable.numCols_ofMatrix,List.map_range_eq_ofFn]
    apply congrArg List.ofFn
    funext l
    apply tabulate_ofMatrix
    intro i j
    rw [entry_eq,form_eq,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
    rfl

theorem system_eq (L : System d) :
    system (RowTable.ofMatrix A) (List.ofFn b) (blocks L) = blocks (Equations.system A b L) := by
  simp [system,Rational.Equations.Binary.N_eq,Rational.Equations.Binary.offset_eq,blocks,
    block,Equations.system,Equations.constraint,Function.comp_def,pencil_eq]

end Correctness

section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {M : α → RatTable} {p : α → List ℚ}
    {P : α → Data} {L : α → List Data}

@[fun_prop] theorem form_comp {f : α → ℚ × List ℚ}
    (hM : ComputableInPolyTime M e RatTable.enc)
    (hp : ComputableInPolyTime p e (encList encRat))
    (hf : ComputableInPolyTime f e (encProd encRat (encList encRat))) :
    ComputableInPolyTime (fun a => form (M a) (p a) (f a)) e
      (encProd encRat (encList encRat)) := by
  polytime [form]

@[fun_prop] theorem entry_comp {i j : α → ℕ}
    (hP : ComputableInPolyTime P e encData)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => entry (P a) (i a) (j a)) e
      (encProd encRat (encList encRat)) := by
  unfold encData at hP
  polytime [entry]

@[fun_prop] theorem pencil_comp (hM : ComputableInPolyTime M e RatTable.enc)
    (hp : ComputableInPolyTime p e (encList encRat)) (hP : ComputableInPolyTime P e encData) :
    ComputableInPolyTime (fun a => pencil (M a) (p a) (P a)) e encData := by
  unfold encData at *
  polytime [pencil]

@[fun_prop] theorem system_comp (hM : ComputableInPolyTime M e RatTable.enc)
    (hp : ComputableInPolyTime p e (encList encRat))
    (hL : ComputableInPolyTime L e (encList encData)) :
    ComputableInPolyTime (fun a => system (M a) (p a) (L a)) e (encList encData) := by
  polytime [system]

end Complexity


section Family
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
variable {α : Type} {e : α ↪ List Bool} {m d n : α → ℕ}
    {A : ∀ a, Matrix (Fin (m a)) (Fin (d a)) ℚ} {b : ∀ a, Fin (m a) → ℚ}

theorem form_polyTime {f : ∀ a, Form (d a)}
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hf : ComputableInPolyTime (fun a => ((f a).1,List.ofFn (f a).2)) e
      (encProd encRat (encList encRat))) :
    ComputableInPolyTime
      (fun a => ((Equations.form (A a) (b a) (f a)).1,
        List.ofFn (Equations.form (A a) (b a) (f a)).2)) e (encProd encRat (encList encRat)) :=
  (form_comp (N_polyTime hA) (offset_polyTime hA hb) hf).of_enc_eq fun a =>
    congrArg _ (form_eq (A a) (b a) (f a)).symm

theorem pencil_polyTime {P : ∀ a, Pencil (d a) (n a)}
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hP : ComputableInPolyTime (fun a => pack (P a)) e encData) :
    ComputableInPolyTime (fun a => pack (Equations.pencil (A a) (b a) (P a))) e encData :=
  (pencil_comp (N_polyTime hA) (offset_polyTime hA hb) hP).of_enc_eq fun a =>
    congrArg _ (pencil_eq (A a) (b a) (P a)).symm

theorem system_polyTime {L : ∀ a, System (d a)}
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData)) :
    ComputableInPolyTime (fun a => blocks (Equations.system (A a) (b a) (L a))) e
      (encList encData) :=
  (system_comp hA hb hL).of_enc_eq fun a => congrArg _ (system_eq (A a) (b a) (L a)).symm

end Family

end MatrixAlgorithms.SDP.Equations.Binary
