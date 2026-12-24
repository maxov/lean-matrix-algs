import Algorithms.Solvers.SDP.Binary.Compile

/-! Compute the outer box and the margin using binary rational arithmetic. -/
namespace MatrixAlgorithms.SDP.Binary.JointData
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM Joint
open scoped RatTable
variable {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (R S ε : ℚ)

def padSum (P : Data) (c : List ℚ) (S : ℚ) :=
  sumQ P.2.length fun i => |c.getD i 0| + S * tableMass (coeff P i) + 1

def boxSize (P : Data) (c : List ℚ) (R S : ℚ) :=
  let q := padSum P c S
  R + S + (tableMass P.1 + 1) + q + R*q

def marginSize (P : Data) (c : List ℚ) (R S ε : ℚ) :=
  let m := tableMass P.1
  let q := padSum P c S
  let r := width P.1.numRows R
  ε / (ε + (S*(m+1) + S*m + R*q) + r) * r

theorem padSum_eq : padSum (pack P) (List.ofFn c) S = total P c S := by
  simp [padSum,sumQ_eq,total,pad,List.getD_eq_getElem?_getD]

theorem boxSize_eq : boxSize (pack P) (List.ofFn c) R S = extent P c R S := by
  simp only [boxSize,padSum_eq,show (pack P).1 = RowTable.ofMatrix P.base from rfl,
    tableMass_eq,extent]

theorem marginSize_eq :
    marginSize (pack P) (List.ofFn c) R S ε = reserve P c R S ε := by
  simp only [marginSize,padSum_eq,show (pack P).1 = RowTable.ofMatrix P.base from rfl,
    RowTable.numRows_ofMatrix,tableMass_eq,reserve,share,overhead]

attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {B : α → Data} {C : α → List ℚ} {r s δ : α → ℚ}

@[fun_prop] theorem padSum_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat)) (hs : ComputableInPolyTime s e encRat) :
    ComputableInPolyTime (fun a => padSum (B a) (C a) (s a)) e encRat := by
  polytime [padSum,sumQ,coeff]

theorem boxSize_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat)) (hr : ComputableInPolyTime r e encRat)
    (hs : ComputableInPolyTime s e encRat) :
    ComputableInPolyTime (fun a => boxSize (B a) (C a) (r a) (s a)) e encRat := by
  polytime [boxSize]

theorem marginSize_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat)) (hr : ComputableInPolyTime r e encRat)
    (hs : ComputableInPolyTime s e encRat) (he : ComputableInPolyTime δ e encRat) :
    ComputableInPolyTime (fun a => marginSize (B a) (C a) (r a) (s a) (δ a)) e encRat := by
  polytime [marginSize,width]

variable {D N : α → ℕ} {p : ∀ a, Pencil (D a) (N a)} {v : ∀ a, Fin (D a) → ℚ}

theorem dims (hp : ComputableInPolyTime (fun a => pack (p a)) e encData) :
    ComputableInPolyTime D e encUnary ∧ ComputableInPolyTime N e encUnary := by
  let T a := pack (p a)
  have ht : ComputableInPolyTime T e encData := hp
  have hd : ComputableInPolyTime (fun a => (T a).2.length) e encUnary := by polytime
  exact ⟨hd.of_enc_eq fun a => congrArg encUnary (count _).symm,
    show ComputableInPolyTime (fun a => (T a).1.numRows) e encUnary from by polytime⟩

theorem search_polyTime (hp : ComputableInPolyTime (fun a => pack (p a)) e encData)
    (hc : ComputableInPolyTime (fun a => List.ofFn (v a)) e (encList encRat))
    (hr : ComputableInPolyTime r e encRat) (hs : ComputableInPolyTime s e encRat)
    (he : ComputableInPolyTime δ e encRat) :
    ComputableInPolyTime
      (fun a => (search (p a) (v a) (r a) (s a) (δ a)).map List.ofFn)
      e (encSilentOption (encList encRat)) := by
  obtain ⟨hd,hn⟩ := dims hp
  apply find_polyTime
  · polytime [dim]
  · exact (compile_polyTime hp hc hr hs he).of_enc_eq fun _ =>
      congrArg (encList encData) (compile_eq ..).symm
  · exact (boxSize_polyTime hp hc hr hs).of_enc_eq fun _ =>
      congrArg encRat (boxSize_eq ..).symm
  · exact (marginSize_polyTime hp hc hr hs he).of_enc_eq fun _ =>
      congrArg encRat (marginSize_eq ..).symm

end MatrixAlgorithms.SDP.Binary.JointData
