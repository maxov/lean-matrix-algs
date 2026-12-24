import Algorithms.Solvers.SDP.Theory.Pattern
import Algorithms.Solvers.SDP.Binary.Forms

/-! Tabulation and reconstruction of a symmetric matrix with a mask
of free entries and upper and lower bounds on its coordinates. -/
namespace MatrixAlgorithms.SDP.Binary.Mask
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
open scoped RatTable

def coeff (n : ℕ) (diag : ℚ) (free : Bool) (k i j : ℕ) : ℚ :=
  if free then
    (1/2)*((if k = j+n*i+1 then 1 else 0) + (if k = i+n*j+1 then 1 else 0))
  else if k = 0 then if i = j then diag else 0 else 0

def box (n : ℕ) (B : ℚ) : List Data :=
  let d := n*n
  (List.range d).map (fun i => scalar d (fun k =>
    (if k = 0 then B else 0) - (if k = i+1 then 1 else 0))) ++
  (List.range d).map (fun i => scalar d (fun k =>
    (if k = 0 then B else 0) + (if k = i+1 then 1 else 0)))

def read (n : ℕ) (diag : ℚ) (free : Bool) (x : List ℚ) (i j : ℕ) : ℚ :=
  if free then (1/2) * (x.getD (j+n*i) 0 + x.getD (i+n*j) 0)
  else if i = j then diag else 0

variable {n : ℕ} (P : Pattern n)

theorem coeff_eq (k : Fin (n*n+1)) (i j : Fin n) :
    coeff n P.diag (P.free i j) k.val i.val j.val = slot (P.entry i j) k := by
  rw [coeff,Pattern.entry]
  split
  · simp [Pattern.field,mul_add,mul_ite]
  · simp [Fin.val_inj]

theorem box_eq (m : ℕ) (B : ℚ) : box m B = blocks (Pattern.box m B) := by
  simp only [box,blocks,Pattern.box,List.map_append,List.map_ofFn,List.map_range_eq_ofFn,
    Function.comp_def]
  congr 1 <;> apply congrArg List.ofFn <;> ext i : 1 <;> apply scalar_eq <;> intro k <;> simp

theorem read_eq (v : Pattern.Array n ℚ) (i j : Fin n) :
    read n P.diag (P.free i j) (List.ofFn v) i.val j.val = P.read v i j := by
  rw [read,Pattern.read,Matrix.of_apply]
  split
  · have get (a b : Fin n) :
        (List.ofFn v).getD (b.val+n*a.val) 0 = v (Pattern.field a b) := by
      change (List.ofFn v).getD (Pattern.field a b).val 0 = _
      simp [List.getD_eq_getElem?_getD]
    rw [get i j,get j i]
  · simp [Fin.val_inj]

attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {m k i j : α → ℕ} {D : α → ℚ}
    {free : α → Bool} {x : α → List ℚ}

@[fun_prop] theorem coeff_polyTime (hm : ComputableInPolyTime m e encUnary)
    (hd : ComputableInPolyTime D e encRat) (hf : ComputableInPolyTime free e encBool)
    (hk : ComputableInPolyTime k e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => coeff (m a) (D a) (free a) (k a) (i a) (j a)) e encRat := by
  polytime [coeff]

@[fun_prop] theorem box_polyTime (hm : ComputableInPolyTime m e encUnary)
    (hd : ComputableInPolyTime D e encRat) :
    ComputableInPolyTime (fun a => box (m a) (D a)) e (encList encData) := by
  polytime [box, encData, scalar, tab]

@[fun_prop] theorem read_polyTime (hm : ComputableInPolyTime m e encUnary)
    (hd : ComputableInPolyTime D e encRat) (hf : ComputableInPolyTime free e encBool)
    (hx : ComputableInPolyTime x e (encList encRat))
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => read (m a) (D a) (free a) (x a) (i a) (j a)) e encRat := by
  polytime [read]

end MatrixAlgorithms.SDP.Binary.Mask
