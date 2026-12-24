import Algorithms.Solvers.SDP.Binary.Columns

/-! Generate all the primal and dual blocks prior to ellipsoid search.
The implementation uses only binary rational operations, unary indices
and lists of tables. -/
namespace MatrixAlgorithms.SDP.Binary.JointData
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM Joint
open scoped RatTable

def head (P : Data) (c : List ℚ) (R S ε : ℚ) : List Data :=
  let d := P.2.length
  let n := P.1.numRows
  let D := dim d n
  [scalar D (fun k => base ε k - gapSlot P c R S k),
    tab D n (entry P), tab D n (y d n), scalar D (fun k => idx k 0),
    scalar D (fun k => base S k - sumQ n (fun i => y d n k i i))]

def body (P : Data) (c : List ℚ) (R : ℚ) : List Data :=
  let d := P.2.length
  let n := P.1.numRows
  let D := dim d n
  (List.range d).map (fun i => scalar D (fun k => base R k - x i k)) ++
  (List.range d).map (fun i => scalar D (fun k => base R k + x i k)) ++
  (List.range d).map (fun i => scalar D (fun k => u d i k - residual P c i k)) ++
  (List.range d).map (fun i => scalar D (fun k => u d i k + residual P c i k))

def compile (P : Data) (c : List ℚ) (R S ε : ℚ) := head P c R S ε ++ body P c R

variable {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (R S ε : ℚ)

theorem compile_eq :
    compile (pack P) (List.ofFn c) R S ε = blocks (system P c R S ε) := by
  have hn : (pack P).1.numRows = n := rfl
  simp only [compile,head,body,hn,count,blocks,system,core,
    List.map_range_eq_ofFn,List.map_append,List.map_cons,
    List.map_ofFn,Function.comp_def,List.append_assoc,List.cons_append,List.nil_append,
    List.cons.injEq]
  refine ⟨scalar_eq _ _ (fun k => ?_),tab_eq _ _ _ (fun k i j => entry_slot P k i j),
    tab_eq _ _ _ (fun k i j => y_slot k i j),scalar_eq _ _ (fun k => ?_),
    scalar_eq _ _ (fun k => ?_),?_⟩
  · simp [base]
  · simp [idx]
  · simp [base,sumQ_eq]
  · refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ (congrArg₂ List.append ?_ ?_))
    all_goals
      apply congrArg List.ofFn
      funext i
      apply scalar_eq
      intro k
      simp [base]

section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {B : α → Data} {C : α → List ℚ} {r s δ : α → ℚ}

@[fun_prop] theorem head_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat))
    (hr : ComputableInPolyTime r e encRat) (hs : ComputableInPolyTime s e encRat)
    (he : ComputableInPolyTime δ e encRat) :
    ComputableInPolyTime (fun a => head (B a) (C a) (r a) (s a) (δ a)) e (encList encData) := by
  polytime [head,scalar,tab,base,sumQ,idx,dim]

@[fun_prop] theorem body_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat))
    (hr : ComputableInPolyTime r e encRat) :
    ComputableInPolyTime (fun a => body (B a) (C a) (r a)) e (encList encData) := by
  polytime [body,scalar,tab,base,x,u,idx,dim]

theorem compile_polyTime (hp : ComputableInPolyTime B e encData)
    (hc : ComputableInPolyTime C e (encList encRat))
    (hr : ComputableInPolyTime r e encRat) (hs : ComputableInPolyTime s e encRat)
    (he : ComputableInPolyTime δ e encRat) :
    ComputableInPolyTime (fun a => compile (B a) (C a) (r a) (s a) (δ a)) e (encList encData) := by
  polytime [compile]

end Complexity
end MatrixAlgorithms.SDP.Binary.JointData
