import Algorithms.Solvers.SDP.Binary.Encoding
import Algorithms.Solvers.SDP.Theory.Stack
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-!
# Paid construction of a single block diagonal pencil

Each output table is tabulated directly. Prefix sums locate the disjoint
intervals of the input blocks. The cost includes all zeros off the block
diagonal and all coefficient tables, even for an empty system.
-/
namespace MatrixAlgorithms.SDP.Binary
namespace Stack
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
open scoped RatTable

def total (L : List RatTable) := (L.map RowTable.numRows).sum

def piece (L : List RatTable) (i j k : ℕ) : ℚ :=
  let start := total (L.take k)
  let T := L.getD k ⟨0,0,[]⟩
  if start ≤ i ∧ start ≤ j ∧ i < start + T.numRows ∧ j < start + T.numRows then
    T.entry (i-start) (j-start)
  else 0

def entry (L : List RatTable) (i j : ℕ) : ℚ :=
  ((List.range L.length).map (piece L i j)).sum

def table (L : List RatTable) : RatTable := RowTable.tabulate (total L) (total L) (entry L)

def assemble (d : ℕ) (L : List Data) : Data :=
  (table (L.map Prod.fst),
   (List.range d).map fun i => table (L.map fun P => P.2.getD i ⟨0,0,[]⟩))

private theorem piece_next (T : RatTable) (L : List RatTable) (i j k : ℕ) :
    piece (T::L) i j (k+1) =
      if T.numRows ≤ i ∧ T.numRows ≤ j then
        piece L (i-T.numRows) (j-T.numRows) k else 0 := by
  simp only [piece,List.take_succ_cons,total,List.map_cons,List.sum_cons,List.getD_cons_succ,
    Nat.sub_sub]
  split_ifs <;> first | rfl | omega

private theorem entry_cons (T : RatTable) (L : List RatTable) (i j : ℕ) :
    entry (T::L) i j =
      (if i < T.numRows ∧ j < T.numRows then T.entry i j else 0) +
      if T.numRows ≤ i ∧ T.numRows ≤ j then entry L (i-T.numRows) (j-T.numRows) else 0 := by
  rw [entry,List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
  congr 1
  · simp [piece,total]
  · simp only [Function.comp_def,piece_next]
    split <;> simp_all [entry]

private theorem table_cons {m n : ℕ} (A : Block m ℚ) {B : Block n ℚ} {L : List RatTable}
    (h : table L = RowTable.ofMatrix B) :
    table (RowTable.ofMatrix A :: L) = RowTable.ofMatrix (System.join A B) := by
  have ht : total L = n := congrArg RowTable.numRows h
  have he (i j : Fin n) : entry L i.val j.val = B i j := by
    have hi : i.val < total L := ht.symm ▸ i.isLt
    have hj : j.val < total L := ht.symm ▸ j.isLt
    rw [← RowTable.entry_tabulate_of_lt (entry L) hi hj]
    rw [← table,h,RowTable.entry_ofMatrix_of_lt _ i.isLt j.isLt]
  have len : total (RowTable.ofMatrix A :: L) = m+n := by
    rw [← ht]
    simp [total]
  rw [table,len]
  apply tabulate_ofMatrix
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [System.join,entry_cons,he,i.isLt,j.isLt]

variable {d : ℕ}

private theorem base_eq (L : System d) :
    table ((blocks L).map Prod.fst) = RowTable.ofMatrix (System.stack L).base := by
  induction L with
  | nil => rfl
  | cons B L ih => exact table_cons B.pencil.base ih

private theorem coeff_eq (L : System d) (i : Fin d) :
    table ((blocks L).map fun P => P.2.getD i.val ⟨0,0,[]⟩) =
      RowTable.ofMatrix ((System.stack L).coeff i) := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    have head : (block B).2.getD i.val ⟨0,0,[]⟩ = RowTable.ofMatrix (B.pencil.coeff i) := by
      simp [block,pack,List.getD_eq_getElem?_getD]
    rw [show blocks (B::L) = block B :: blocks L from rfl,List.map_cons,head]
    exact table_cons (B.pencil.coeff i) ih

theorem total_eq (L : System d) :
    total ((blocks L).map Prod.fst) = System.orderSum L :=
  congrArg RowTable.numRows (base_eq L)

theorem assemble_eq (L : System d) : assemble d (blocks L) = pack (System.stack L) := by
  rw [assemble,base_eq,List.map_range_eq_ofFn,pack]
  exact congrArg (Prod.mk _) (congrArg List.ofFn (funext (coeff_eq L)))

section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {L : α → List RatTable} {i j k : α → ℕ}

@[fun_prop] theorem total_comp (h : ComputableInPolyTime L e (encList RatTable.enc)) :
    ComputableInPolyTime (fun a => total (L a)) e encUnary := by
  exact ComputableInPolyTime.unary_sum.comp (by polytime)

@[fun_prop] theorem piece_comp (h : ComputableInPolyTime L e (encList RatTable.enc))
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun a => piece (L a) (i a) (j a) (k a)) e encRat := by
  polytime [piece]

@[fun_prop] theorem entry_comp (h : ComputableInPolyTime L e (encList RatTable.enc))
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => entry (L a) (i a) (j a)) e encRat := by
  polytime [entry]

@[fun_prop] theorem table_comp (h : ComputableInPolyTime L e (encList RatTable.enc)) :
    ComputableInPolyTime (fun a => table (L a)) e RatTable.enc := by
  polytime [table]

@[fun_prop] theorem assemble_comp {d : α → ℕ} {L : α → List Data}
    (hd : ComputableInPolyTime d e encUnary)
    (hL : ComputableInPolyTime L e (encList encData)) :
    ComputableInPolyTime (fun a => assemble (d a) (L a)) e encData := by
  unfold encData at *
  polytime [assemble]

end Complexity
end Stack

open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable
variable {α : Type} {e : α ↪ List Bool} {d : α → ℕ} {L : ∀ a, System (d a)}

theorem orderSum_polyTime
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData)) :
    ComputableInPolyTime (fun a => System.orderSum (L a)) e encUnary := by
  have h : ComputableInPolyTime (fun a => (blocks (L a)).map Prod.fst) e
      (encList RatTable.enc) := by
    unfold encData at hL
    polytime
  exact (Stack.total_comp h).of_enc_eq fun a => congrArg _ (Stack.total_eq (L a)).symm

theorem stack_polyTime
    (hd : ComputableInPolyTime d e encUnary)
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData)) :
    ComputableInPolyTime (fun a => pack (System.stack (L a))) e encData :=
  (Stack.assemble_comp hd hL).of_enc_eq fun a => congrArg _ (Stack.assemble_eq (L a)).symm

theorem encoded_stack_polyTime :
    ComputableInPolyTime (fun a : Input => pack (System.stack a.2)) enc encData :=
  stack_polyTime (d := fun a : Input => a.1) (L := fun a => a.2) dim_polyTime blocks_polyTime

end MatrixAlgorithms.SDP.Binary
