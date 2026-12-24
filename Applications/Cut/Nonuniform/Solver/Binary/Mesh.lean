import Applications.Cut.Nonuniform.Solver.Binary.Model
import Applications.Cut.Nonuniform.Mesh.Theory.Peak
import Applications.Cut.Nonuniform.Grid.Theory.Fold

/-! The mesh size is kept in binary. No loop traverses the mesh, whose
size as a natural number need not be polynomial in the input length. -/
namespace SC.Solver.Grid
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.SDP.Binary
open scoped RatTable

def largest (xs : List ℚ) (a : ℚ) := xs.foldl max a
def smallest (xs : List ℚ) (a : ℚ) := xs.foldl min a
def up (q : ℚ) : ℚ := (⌈q⌉₊ : ℚ)

def length (W : RatTable) (r : ℚ) : ℚ :=
  up (largest (W.rows.flatten.map fun q => r / q) 0) + 1

def index (W : RatTable) (r m : ℚ) (x z : ℕ) : ℚ :=
  up ((W.entry x z - r) / (r / m))

def mean (W : RatTable) (r : ℚ) (f : List ℚ) (z : ℕ) : ℚ :=
  sumQ W.numRows (fun j => if W.entry z j ≤ 4*r then f.getD j 0 else 0) /
    sumQ W.numRows (fun j => if W.entry z j ≤ 4*r then 1 else 0)

private theorem largest_le (xs : List ℚ) (a b : ℚ) :
    largest xs a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  unfold largest
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,max_le_iff,and_assoc]

variable {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ)

theorem length_eq : length (Table.table d) r = mesh d r := by
  unfold length up mesh
  rw [Nat.cast_add,Nat.cast_one]
  congr 2
  apply eq_of_forall_ge_iff
  intro b
  simp [Nat.ceil_le,largest_le,Table.table,RowTable.ofMatrix,
    Finset.sup_le_iff,Prod.forall]

theorem index_eq (m : ℕ) (x z : Fin n) :
    index (Table.table d) r m x.val z.val = fastIndex d x r m z := by
  simp [index,up,Table.table,fastIndex]

theorem mean_eq (v : Fin n → ℚ) (z : Fin n) :
    mean (Table.table d) r (List.ofFn v) z.val = rationalMean (fastInner d z r) v := by
  simp only [mean,sumQ_eq,Table.table,RowTable.numRows_ofMatrix,rationalMean,fastInner,
    Finset.sum_filter]
  simp [List.getD_eq_getElem?_getD,←Finset.sum_filter]


attribute [local irreducible] encRat encNat encIntBin RatTable.enc
variable {α : Type} {e : α ↪ List Bool}
  {W : α → RatTable} {R M : α → ℚ} {x z : α → ℕ} {f : α → List ℚ}

@[fun_prop] theorem largest_polyTime {v : α → List ℚ} {a : α → ℚ}
    (hv : ComputableInPolyTime v e (encList encRat)) (ha : ComputableInPolyTime a e encRat) :
    ComputableInPolyTime (fun t => largest (v t) (a t)) e encRat :=
  ComputableInPolyTime.rat_listMaxD.comp (ha.prod hv)

@[fun_prop] theorem smallest_polyTime {v : α → List ℚ} {a : α → ℚ}
    (hv : ComputableInPolyTime v e (encList encRat)) (ha : ComputableInPolyTime a e encRat) :
    ComputableInPolyTime (fun t => smallest (v t) (a t)) e encRat :=
  ComputableInPolyTime.rat_listMinD.comp (ha.prod hv)

@[fun_prop] theorem up_polyTime : ComputableInPolyTime up encRat encRat := by
  have h : ComputableInPolyTime (fun q : ℚ => -((-q).floor)) encRat encIntBin := by polytime
  refine (ComputableInPolyTime.rat_natCast.comp
    (ComputableInPolyTime.intBin_toNat.comp h)).of_enc_eq fun q => ?_
  change encRat (⌈q⌉₊ : ℚ) = encRat (Int.toNat (-⌊-q⌋) : ℚ)
  simp [Int.floor_neg,Int.ceil_toNat]

@[fun_prop] theorem length_polyTime (hw : ComputableInPolyTime W e RatTable.enc)
    (hr : ComputableInPolyTime R e encRat) :
    ComputableInPolyTime (fun a => length (W a) (R a)) e encRat := by
  polytime [length]

@[fun_prop] theorem index_polyTime (hw : ComputableInPolyTime W e RatTable.enc)
    (hr : ComputableInPolyTime R e encRat) (hm : ComputableInPolyTime M e encRat)
    (hx : ComputableInPolyTime x e encUnary) (hz : ComputableInPolyTime z e encUnary) :
    ComputableInPolyTime (fun a => index (W a) (R a) (M a) (x a) (z a)) e encRat := by
  polytime [index]

@[fun_prop] theorem mean_polyTime (hw : ComputableInPolyTime W e RatTable.enc)
    (hr : ComputableInPolyTime R e encRat) (hf : ComputableInPolyTime f e (encList encRat))
    (hz : ComputableInPolyTime z e encUnary) :
    ComputableInPolyTime (fun a => mean (W a) (R a) (f a) (z a)) e encRat := by
  polytime [mean,sumQ]

end SC.Solver.Grid
