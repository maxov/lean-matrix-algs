import Algorithms.Solvers.SDP.Binary.Solve
import Algorithms.Solvers.SDP.Theory.Check

/-! Verify externally supplied witnesses using the same binary data layout
as the solver. Positivity is checked only after testing symmetry. -/
namespace MatrixAlgorithms.SDP.Binary.Check
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
open scoped RatTable Matrix

def psd (T : RatTable) :=
  ((List.range T.numRows).all fun i =>
    (List.range T.numRows).all fun j => decide (T.entry j i = T.entry i j)) &&
      (PSD.Binary.search T).isNone

def pairing (Y A : RatTable) :=
  sumQ Y.numRows fun i => sumQ Y.numRows fun j => Y.entry i j * A.entry j i

def span (R : ℚ) (c : List ℚ) := R * (c.map fun a => |a|).sum

def lower (P : Data) (c : List ℚ) (R : ℚ) (Y : RatTable) :=
  -pairing Y P.1 - span R ((List.range c.length).map fun i =>
    c.getD i 0 - pairing Y (JointData.coeff P i))

def infeasible (P : Data) (c : List ℚ) (R : ℚ) (Y : RatTable) :=
  psd Y && decide (span R c < lower P c R Y)

def optimal (P : Data) (c : List ℚ) (R ε : ℚ) (x : List ℚ) (Y : RatTable) :=
  psd Y && psd (eval P x) && (x.all fun a => decide (|a| ≤ R)) &&
    decide (dot c x ≤ lower P c R Y + ε)

variable {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (R ε : ℚ)
  (x : Fin d → ℚ) (Y : Block n ℚ)

private theorem allRange (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ i : Fin n, f i.val = true := by
  simp [List.all_eq_true,Fin.forall_iff]

@[simp] theorem psd_eq : psd (RowTable.ofMatrix Y) = checkPSD Y := by
  apply Bool.eq_iff_iff.mpr
  simp only [psd,checkPSD,Bool.and_eq_true,allRange,decide_eq_true_eq,
    RowTable.numRows_ofMatrix,Option.isNone_iff_eq_none]
  have same : (∀ i j : Fin n, (RowTable.ofMatrix Y).entry j.val i.val =
      (RowTable.ofMatrix Y).entry i.val j.val) ↔ Yᵀ = Y := by
    simp
    exact ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h i) j⟩
  rw [same]
  exact and_congr_right fun h => by rw [PSD.Binary.search_ofMatrix _ h,Option.map_eq_none_iff]

@[simp] theorem pairing_eq (A : Block n ℚ) :
    pairing (RowTable.ofMatrix Y) (RowTable.ofMatrix A) = (Y*A).trace := by
  simp [pairing,sumQ_eq,Matrix.trace,Matrix.mul_apply]

@[simp] theorem span_eq : span R (List.ofFn c) = rangeBound R c := by
  simp [span,List.map_ofFn,List.sum_ofFn,Function.comp_def,rangeBound]

@[simp] theorem lower_eq :
    lower (pack P) (List.ofFn c) R (RowTable.ofMatrix Y) = P.bound c R Y := by
  simp [lower,Pencil.bound,List.map_range_eq_ofFn,List.getD_eq_getElem?_getD,
    show (pack P).1 = RowTable.ofMatrix P.base from rfl]

theorem infeasible_eq :
    infeasible (pack P) (List.ofFn c) R (RowTable.ofMatrix Y) = P.reject c R Y := by
  simp [infeasible,Pencil.reject]

theorem optimal_eq :
    optimal (pack P) (List.ofFn c) R ε (List.ofFn x) (RowTable.ofMatrix Y) =
      P.checkGap c R ε x Y := by
  apply Bool.eq_iff_iff.mpr
  simp [optimal,Pencil.checkGap,eval_eq,List.all_eq_true]


attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool}
  {B : α → Data} {A Z : α → RatTable} {C X : α → List ℚ} {r δ : α → ℚ}

@[fun_prop] theorem psd_polyTime : ComputableInPolyTime psd RatTable.enc encBool := by
  polytime [psd]

@[fun_prop] theorem pairing_polyTime (hz : ComputableInPolyTime Z e RatTable.enc)
    (ha : ComputableInPolyTime A e RatTable.enc) :
    ComputableInPolyTime (fun a => pairing (Z a) (A a)) e encRat := by
  polytime [pairing,sumQ]

@[fun_prop] theorem lower_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat)) (hr : ComputableInPolyTime r e encRat)
    (hz : ComputableInPolyTime Z e RatTable.enc) :
    ComputableInPolyTime (fun a => lower (B a) (C a) (r a) (Z a)) e encRat := by
  polytime [lower,span,JointData.coeff]

theorem infeasible_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat)) (hr : ComputableInPolyTime r e encRat)
    (hz : ComputableInPolyTime Z e RatTable.enc) :
    ComputableInPolyTime (fun a => infeasible (B a) (C a) (r a) (Z a)) e encBool := by
  polytime [infeasible,span]

theorem optimal_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat)) (hr : ComputableInPolyTime r e encRat)
    (he : ComputableInPolyTime δ e encRat) (hx : ComputableInPolyTime X e (encList encRat))
    (hz : ComputableInPolyTime Z e RatTable.enc) :
    ComputableInPolyTime (fun a => optimal (B a) (C a) (r a) (δ a) (X a) (Z a)) e encBool := by
  polytime [optimal]

end MatrixAlgorithms.SDP.Binary.Check
