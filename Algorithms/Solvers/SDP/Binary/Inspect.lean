import Algorithms.Solvers.Ellipsoid.Binary.Oracle
import Algorithms.Solvers.SDP.Binary.Bounded

/-!
# Standalone bounded minimization and certificate inspection

The solver and verifier each use one uniform binary transducer. A proposed
certificate is interpreted at the dimensions fixed by the input problem,
ignoring excess entries and reading missing entries as zero. The verifier
checks this precise interpretation, including proposals from other sources.
-/
namespace MatrixAlgorithms.SDP.Equations.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM SDP.Binary
open scoped RatTable

abbrev Task := (Instance × List ℚ) × ℚ × ℚ × ℚ
abbrev encTask := encProd (encProd encInstance (encList encRat))
  (encProd encRat (encProd encRat encRat))

def objective (p : Task) := Ellipsoid.Binary.argument (fun x : Instance => x.d) p.1

def minimize (p : Task) : Option Output :=
  (Equations.bounded p.1.1.matrix p.1.1.rhs p.1.1.inequalities (objective p)
    p.2.1 p.2.2.1 p.2.2.2).map report

def decode (d n : ℕ) (a : Option Output) : Option (Answer d n) :=
  a.map fun z => ⟨fun i => z.1.getD i.val 0,z.2.1,Matrix.of fun i j => z.2.2.entry i.val j.val⟩

def size (p : Task) := order p.1.1.matrix p.1.1.rhs p.1.1.inequalities p.2.1

def inspect (p : Task) (a : Option Output) : Bool :=
  check p.1.1.matrix p.1.1.rhs p.1.1.inequalities (objective p) p.2.1 p.2.2.1 p.2.2.2
    (decode p.1.1.d (size p) a)

theorem inspect_sound (p : Task) (a : Option Output) (h : inspect p a) :
    Valid p.1.1.matrix p.1.1.rhs p.1.1.inequalities (objective p) p.2.1 p.2.2.1 p.2.2.2
      (decode p.1.1.d (size p) a) := check_sound h

theorem decode_report {d n : ℕ} (a : Option (Answer d n)) :
    decode d n (a.map report) = a := by
  rcases a with _|⟨x,t,Y⟩
  · rfl
  · simp [decode,report,List.getD_eq_getElem?_getD]
    rfl

theorem minimize_checked (p : Task) (hr : 0 ≤ p.2.1) (he : 0 < p.2.2.1) (hd : 0 < p.2.2.2) :
    inspect p (minimize p) = true := by
  rw [inspect,minimize]
  unfold size
  rw [decode_report]
  exact bounded_checked _ _ _ _ hr he hd

section Complexity
attribute [local irreducible] RatTable.enc encRat

private theorem input_polyTime :
    ComputableInPolyTime (fun p : Task => p.1.1) encTask encInstance := by
  unfold encTask
  polytime

private theorem objective_polyTime :
    ComputableInPolyTime (fun p : Task => List.ofFn (objective p)) encTask (encList encRat) := by
  have hd : ComputableInPolyTime (fun x : Instance => x.d) encInstance encUnary :=
    (show ComputableInPolyTime (fun T : RatTable => T.numCols) RatTable.enc encUnary
      by polytime).comp matrix_polyTime
  exact (Ellipsoid.Binary.argument_polyTime hd).comp (ComputableInPolyTime.fst _ (encProd encRat (encProd encRat encRat)))
    |>.of_enc_eq fun _ => rfl

theorem minimize_polyTime : ComputableInPolyTime minimize encTask encResult :=
  bounded_polyTime (α := Task) (e := encTask) (m := fun p => p.1.1.m) (d := fun p => p.1.1.d)
    (A := fun p => p.1.1.matrix) (b := fun p => p.1.1.rhs) (L := fun p => p.1.1.inequalities)
    (c := objective) (R := fun p => p.2.1) (ε := fun p => p.2.2.1) (δ := fun p => p.2.2.2)
    (matrix_polyTime.comp input_polyTime) (rhs_polyTime.comp input_polyTime)
    (inequalities_polyTime.comp input_polyTime) objective_polyTime
    (by unfold encTask; polytime) (by unfold encTask; polytime) (by unfold encTask; polytime)

private theorem decode_polyTime {α : Type} {e : α ↪ List Bool} {d n : α → ℕ}
    {a : α → Option Output} (hd : ComputableInPolyTime d e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (ha : ComputableInPolyTime a e encResult) :
    ComputableInPolyTime (fun x => (decode (d x) (n x) (a x)).map report) e encResult := by
  have aux : ComputableInPolyTime
      (fun x => (a x).map fun z =>
        ((List.range (d x)).map fun i => z.1.getD i 0,z.2.1,
         RowTable.tabulate (n x) (n x) fun i j => z.2.2.entry i j)) e encResult := by
    unfold encResult encOutput at *
    polytime
  apply aux.of_enc_eq
  intro x
  cases a x with
  | none => rfl
  | some z =>
    simp only [decode,Option.map_some,report,List.map_range_eq_ofFn]
    rw [Rational.Binary.tabulate_ofMatrix _ (Matrix.of fun i j : Fin (n x) =>
      z.2.2.entry i.val j.val) (fun _ _ => rfl)]



theorem inspect_polyTime :
    ComputableInPolyTime (fun p : Task × Option Output => inspect p.1 p.2)
      (encProd encTask encResult) encBool := by
  have fst := ComputableInPolyTime.fst encTask encResult
  have snd := ComputableInPolyTime.snd encTask encResult
  have hA := matrix_polyTime.comp (input_polyTime.comp fst)
  have hb := rhs_polyTime.comp (input_polyTime.comp fst)
  have hL := inequalities_polyTime.comp (input_polyTime.comp fst)
  have hr : ComputableInPolyTime (fun p : Task × Option Output => p.1.2.1)
      (encProd encTask encResult) encRat := by unfold encTask; polytime
  have he : ComputableInPolyTime (fun p : Task × Option Output => p.1.2.2.1)
      (encProd encTask encResult) encRat := by unfold encTask; polytime
  have hd : ComputableInPolyTime (fun p : Task × Option Output => p.1.2.2.2)
      (encProd encTask encResult) encRat := by unfold encTask; polytime
  have sizePT : ComputableInPolyTime (fun p : Task × Option Output => size p.1)
      (encProd encTask encResult) encUnary := by
    have hM := model_comp hA hb hL hr
    have hn : ComputableInPolyTime (fun P : Data => P.1.numRows) encData encUnary := by
      unfold encData
      polytime
    refine (hn.comp hM).of_enc_eq fun p => ?_
    change _ = encUnary (model (RowTable.ofMatrix p.1.1.1.matrix) (List.ofFn p.1.1.1.rhs)
      (blocks p.1.1.1.inequalities) p.1.2.1).1.numRows
    rw [model_eq]
    rfl
  have dim : ComputableInPolyTime (fun p : Task × Option Output => p.1.1.1.d)
      (encProd encTask encResult) encUnary :=
    (show ComputableInPolyTime (fun T : RatTable => T.numCols) RatTable.enc encUnary
      by polytime).comp hA
  have hw := decode_polyTime dim sizePT snd
  apply (verify_comp hA hb hL (objective_polyTime.comp fst) hr he hd hw).of_enc_eq
  intro p
  exact congrArg encBool (verify_eq p.1.1.1.matrix p.1.1.1.rhs p.1.1.1.inequalities
    (objective p.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2 (decode _ _ p.2)).symm

end Complexity

end MatrixAlgorithms.SDP.Equations.Binary
