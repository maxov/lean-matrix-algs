import Algorithms.Solvers.SDP.Binary.Forms

/-! Compute individual coefficients of the lifted constraints from row tables. -/
namespace MatrixAlgorithms.SDP.Binary.JointData
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM Joint
open scoped RatTable Matrix

def idx (k l : ℕ) : ℚ := if k = l+1 then 1 else 0
def base (a : ℚ) (k : ℕ) : ℚ := if k = 0 then a else 0
def x (i k : ℕ) := idx k (i+1)
def u (d i k : ℕ) := idx k (d+i+1)
def raw (d n i j : ℕ) := d+(d+(j+n*i))+1
def y (d n k i j : ℕ) : ℚ :=
  1/2 * (idx k (raw d n i j) + idx k (raw d n j i))

def coeff (P : Data) (i : ℕ) := P.2.getD i (⟨0,0,[]⟩ : RatTable)

def entry (P : Data) (k i j : ℕ) :=
  base (P.1.entry i j) k + sumQ P.2.length (fun a => (coeff P a).entry i j * x a k)
    + (if i = j then 1 else 0) * idx k 0

def pairing (d : ℕ) (A : RatTable) (k : ℕ) :=
  sumQ A.numRows fun i => sumQ A.numRows fun j => A.entry j i * y d A.numRows k i j

def residual (P : Data) (c : List ℚ) (i k : ℕ) :=
  base (c.getD i 0) k - pairing P.2.length (coeff P i) k

def gapSlot (P : Data) (c : List ℚ) (R S : ℚ) (k : ℕ) :=
  sumQ P.2.length (fun i => c.getD i 0 * x i k) + S * idx k 0 + pairing P.2.length P.1 k +
    R * sumQ P.2.length (fun i => u P.2.length i k)

variable {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (k : Fin (dim d n + 1))

@[simp] theorem coeff_pack (i : Fin d) : coeff (pack P) i.val = RowTable.ofMatrix (P.coeff i) := by
  simp [coeff,pack,List.getD_eq_getElem?_getD]

@[simp] theorem x_slot (i : Fin d) : x i.val k.val = slot (Form.coord (xi n i)) k :=
  (slot_coord (xi n i) k).symm

@[simp] theorem u_slot (i : Fin d) : u d i.val k.val = slot (Form.coord (ui n i)) k :=
  (slot_coord (ui n i) k).symm

@[simp] theorem y_slot (i j : Fin n) :
    y d n k.val i.val j.val = slot (yEntry d i j) k := by
  rw [yEntry,slot_smul,slot_add,slot_coord,slot_coord]
  rfl

@[simp] theorem count : (pack P).2.length = d := List.length_ofFn

@[simp] theorem entry_slot (i j : Fin n) :
    entry (pack P) k.val i.val j.val = slot (pEntry P i j) k := by
  simp only [pEntry,slot_add,slot_smul]
  simp [entry,sumQ_eq,base,Matrix.one_apply,Fin.val_inj,idx,pack,coeff,
    List.getD_eq_getElem?_getD]

@[simp] theorem pairing_slot (A : Block n ℚ) :
    pairing d (RowTable.ofMatrix A) k.val = slot (pair d A) k := by
  simp [pairing,sumQ_eq,pair]

@[simp] theorem residual_slot (i : Fin d) :
    residual (pack P) (List.ofFn c) i.val k.val = slot (diff P c i) k := by
  simp [residual,base,diff,List.getD_eq_getElem?_getD]

@[simp] theorem gap_slot (R S : ℚ) :
    gapSlot (pack P) (List.ofFn c) R S k.val = slot (gap P c R S) k := by
  simp only [gapSlot,count,gap,slot_add,slot_smul,slot_sum,sumQ_eq]
  simp [List.getD_eq_getElem?_getD,idx,show (pack P).1 = RowTable.ofMatrix P.base from rfl]


section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {D I J K : α → ℕ}
  {A : α → RatTable} {B : α → Data} {C : α → List ℚ} {R S : α → ℚ}

@[fun_prop] theorem y_polyTime {N : α → ℕ}
    (hd : ComputableInPolyTime D e encUnary) (hn : ComputableInPolyTime N e encUnary)
    (hk : ComputableInPolyTime K e encUnary) (hi : ComputableInPolyTime I e encUnary)
    (hj : ComputableInPolyTime J e encUnary) :
    ComputableInPolyTime (fun a => y (D a) (N a) (K a) (I a) (J a)) e encRat := by
  polytime [y,raw,idx]

@[fun_prop] theorem entry_polyTime (hp : ComputableInPolyTime B e encData)
    (hk : ComputableInPolyTime K e encUnary) (hi : ComputableInPolyTime I e encUnary)
    (hj : ComputableInPolyTime J e encUnary) :
    ComputableInPolyTime (fun a => entry (B a) (K a) (I a) (J a)) e encRat := by
  polytime [entry,base,sumQ,x,idx,coeff]

@[fun_prop] theorem pairing_polyTime (hd : ComputableInPolyTime D e encUnary)
    (ha : ComputableInPolyTime A e RatTable.enc) (hk : ComputableInPolyTime K e encUnary) :
    ComputableInPolyTime (fun a => pairing (D a) (A a) (K a)) e encRat := by
  polytime [pairing,sumQ]

@[fun_prop] theorem residual_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat))
    (hi : ComputableInPolyTime I e encUnary) (hk : ComputableInPolyTime K e encUnary) :
    ComputableInPolyTime (fun a => residual (B a) (C a) (I a) (K a)) e encRat := by
  polytime [residual,base,coeff]

@[fun_prop] theorem gapSlot_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat))
    (hr : ComputableInPolyTime R e encRat) (hs : ComputableInPolyTime S e encRat)
    (hk : ComputableInPolyTime K e encUnary) :
    ComputableInPolyTime (fun a => gapSlot (B a) (C a) (R a) (S a) (K a)) e encRat := by
  polytime [gapSlot,sumQ,u,x,idx]

end Complexity
end MatrixAlgorithms.SDP.Binary.JointData
