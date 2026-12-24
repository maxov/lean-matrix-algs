import Algorithms.Solvers.SDP.Binary.Affine
import Algorithms.Solvers.SDP.Binary.Box
import Algorithms.Solvers.SDP.Binary.Stack
import Algorithms.Solvers.SDP.Binary.CheckSlack
import Algorithms.Solvers.SDP.Theory.Bounded

/-!
# Binary readout of the bounded affine solver

A present answer holds the full rational candidate, its residual and
the dual matrix for the reduced problem. The residual comparison
distinguishes a primal solution from a dual rejection. Absence is also
verifiable by elimination or the direct test at zero radius.
-/
namespace MatrixAlgorithms.SDP.Equations.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM SDP.Binary
open MatrixAlgorithms.Rational.Equations MatrixAlgorithms.Rational.Binary
open scoped RatTable Matrix

abbrev encResult := encSilentOption encOutput

def model (T : RatTable) (b : List ℚ) (L : List Data) (R : ℚ) :=
  Stack.assemble (Rational.Equations.Binary.k T) (system T b (boxed T.numCols L R))

def available (T : RatTable) (b : List ℚ) (L : List Data) (R : ℚ) :=
  if R = 0 then (b.all fun x => decide (x = 0)) &&
    (oracle L (List.replicate T.numCols 0)).isNone
  else (Rational.Equations.Binary.solution T b).isSome

def readout (T : RatTable) (b : List ℚ) (L : List Data) (R : ℚ) (a : Output) : Option Output :=
  if available T b L R then
    if R = 0 then
      let n := (model T b L R).1.numRows
      some (List.replicate T.numCols 0,0,RowTable.tabulate n n fun _ _ => 0)
    else some (Rational.Equations.Binary.lift T b a.1,a.2)
  else none

def verify (T : RatTable) (b : List ℚ) (L : List Data) (c : List ℚ) (R ε δ : ℚ)
    (result : Option Output) : Bool :=
  result.elim (!(available T b L R)) fun a =>
    let P := model T b L R
    let w := vecMul c (Rational.Equations.Binary.N T)
    if a.2.1 ≤ δ then
      ((List.range T.numRows).all fun i => decide ((mulVec T a.1).getD i 0 = b.getD i 0)) &&
        (decide (R ≠ 0) || decide (a.2.1 = 0)) &&
        Check.slack P w R ε δ (Rational.Equations.Binary.project T a.1) a.2.1 a.2.2
    else Check.infeasible P w R a.2.2

section Correctness
variable {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (L : System d) (c : Fin d → ℚ) (R ε δ : ℚ)

theorem model_eq :
    model (RowTable.ofMatrix A) (List.ofFn b) (blocks L) R = pack (Equations.model A b L R) := by
  unfold model
  rw [RowTable.numCols_ofMatrix,boxed_eq,system_eq]
  exact Stack.assemble_eq _

private theorem zeros : List.replicate d (0 : ℚ) = List.ofFn (0 : Fin d → ℚ) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

theorem available_eq :
    available (RowTable.ofMatrix A) (List.ofFn b) (blocks L) R =
      Equations.available A b L R := by
  rw [available,Equations.available,RowTable.numCols_ofMatrix,zeros,oracle_eq]
  split
  · apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true,funext_iff]
  · rfl

theorem readout_eq :
    readout (RowTable.ofMatrix A) (List.ofFn b) (blocks L) R
      (report ((Equations.model A b L R).bounded (c ᵥ* N A) R ε δ)) =
      (Equations.bounded A b L c R ε δ).map report := by
  rw [readout,Equations.bounded,available_eq,model_eq]
  split
  · split
    · rw [RowTable.numCols_ofMatrix,zeros]
      have hz (n : ℕ) : RowTable.tabulate n n (fun _ _ => (0 : ℚ)) =
          RowTable.ofMatrix (0 : Block n ℚ) := tabulate_ofMatrix _ _ (fun _ _ => rfl)
      dsimp only
      rw [hz]
      rfl
    · simp [report,Rational.Equations.Binary.lift_eq]
  · rfl

theorem verify_eq (a : Result A b L R) :
    verify (RowTable.ofMatrix A) (List.ofFn b) (blocks L) (List.ofFn c) R ε δ
      (a.map report) = check A b L c R ε δ a := by
  cases a with
  | none => simp [verify,check,available_eq]
  | some a =>
    have eq : ((List.range m).all fun i =>
        decide ((List.ofFn (A *ᵥ a.x)).getD i 0 = (List.ofFn b).getD i 0)) =
        decide (A *ᵥ a.x = b) := by
      apply Bool.eq_iff_iff.mpr
      simp +contextual [List.all_eq_true,Fin.forall_iff,funext_iff,List.getD_eq_getElem?_getD]
    simp only [verify,check,Option.map_some,Option.elim_some,report,model_eq,
      RowTable.numRows_ofMatrix,mulVec_ofMatrix,eq,Rational.Equations.Binary.N_eq,
      vecMul_ofMatrix,Rational.Equations.Binary.project_eq,Check.slack_eq,Check.infeasible_eq]

end Correctness


section Complexity
attribute [local irreducible] RatTable.enc encRat
attribute [local fun_prop] Check.infeasible_polyTime
variable {α : Type} {e : α ↪ List Bool} {T : α → RatTable} {b c : α → List ℚ}
    {L : α → List Data} {R ε δ : α → ℚ}

@[fun_prop] theorem model_comp (hT : ComputableInPolyTime T e RatTable.enc)
    (hb : ComputableInPolyTime b e (encList encRat))
    (hL : ComputableInPolyTime L e (encList encData)) (hr : ComputableInPolyTime R e encRat) :
    ComputableInPolyTime (fun a => model (T a) (b a) (L a) (R a)) e encData := by
  polytime [model]

@[fun_prop] theorem available_comp (hT : ComputableInPolyTime T e RatTable.enc)
    (hb : ComputableInPolyTime b e (encList encRat))
    (hL : ComputableInPolyTime L e (encList encData)) (hr : ComputableInPolyTime R e encRat) :
    ComputableInPolyTime (fun a => available (T a) (b a) (L a) (R a)) e encBool := by
  polytime [available]

theorem readout_comp {a : α → Output} (hT : ComputableInPolyTime T e RatTable.enc)
    (hb : ComputableInPolyTime b e (encList encRat))
    (hL : ComputableInPolyTime L e (encList encData)) (hr : ComputableInPolyTime R e encRat)
    (ha : ComputableInPolyTime a e encOutput) :
    ComputableInPolyTime (fun x => readout (T x) (b x) (L x) (R x) (a x)) e encResult := by
  unfold encResult encOutput at *
  have hM := model_comp hT hb hL hr
  unfold encData at hM
  polytime [readout]

theorem verify_comp {a : α → Option Output} (hT : ComputableInPolyTime T e RatTable.enc)
    (hb : ComputableInPolyTime b e (encList encRat))
    (hL : ComputableInPolyTime L e (encList encData))
    (hc : ComputableInPolyTime c e (encList encRat)) (hr : ComputableInPolyTime R e encRat)
    (he : ComputableInPolyTime ε e encRat) (hd : ComputableInPolyTime δ e encRat)
    (ha : ComputableInPolyTime a e encResult) :
    ComputableInPolyTime (fun x => verify (T x) (b x) (L x) (c x) (R x) (ε x) (δ x) (a x))
      e encBool := by
  unfold encResult encOutput at ha
  polytime [verify]

end Complexity


section Family
variable {α : Type} {e : α ↪ List Bool} {m d : α → ℕ}
    {A : ∀ a, Matrix (Fin (m a)) (Fin (d a)) ℚ} {b : ∀ a, Fin (m a) → ℚ}
    {L : ∀ a, System (d a)} {R ε δ : α → ℚ} {c : ∀ a, Fin (d a) → ℚ}

theorem model_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData))
    (hr : ComputableInPolyTime R e encRat) :
    ComputableInPolyTime (fun a => pack (Equations.model (A a) (b a) (L a) (R a))) e encData :=
  (model_comp hA hb hL hr).of_enc_eq fun a => congrArg _ (model_eq (A a) (b a) (L a) (R a)).symm

theorem bounded_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData))
    (hc : ComputableInPolyTime (fun a => List.ofFn (c a)) e (encList encRat))
    (hr : ComputableInPolyTime R e encRat) (he : ComputableInPolyTime ε e encRat)
    (hd : ComputableInPolyTime δ e encRat) :
    ComputableInPolyTime
      (fun a => (Equations.bounded (A a) (b a) (L a) (c a) (R a) (ε a) (δ a)).map report)
      e encResult := by
  have ho : ComputableInPolyTime (fun a => List.ofFn (c a ᵥ* N (A a))) e (encList encRat) :=
    (vecMul_polyTime hc (N_polyTime hA)).of_enc_eq fun a =>
      congrArg _ (vecMul_ofMatrix (c a) (N (A a))).symm
  have hs := SDP.Binary.bounded_polyTime (model_polyTime hA hb hL hr) ho hr he hd
  exact (readout_comp hA hb hL hr hs).of_enc_eq fun a =>
    congrArg _ (readout_eq (A a) (b a) (L a) (c a) (R a) (ε a) (δ a)).symm

end Family

end MatrixAlgorithms.SDP.Equations.Binary
