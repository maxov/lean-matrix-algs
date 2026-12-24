import Applications.Cut.Nonuniform.Components.Theory.Basic
import Algorithms.Matrix.Rational.Binary

/-! Compute a capacity component with synchronous rounds on a bit vector. -/
namespace SC.Solver.Free
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

def mark (n x : ℕ) := (List.range n).map fun i => decide (i = x)

def grow (C : RatTable) (s : List Bool) (_ : ℕ) :=
  (List.range C.numRows).map fun j =>
    s.getD j false || (List.range C.numRows).any fun i =>
      s.getD i false && decide (0 < C.entry i j ∨ 0 < C.entry j i)

def reach (C : RatTable) (x : ℕ) :=
  (List.range C.numRows).foldl (grow C) (mark C.numRows x)

def component (C : RatTable) (x : ℕ) :=
  (reach C x).map (fun b => if b then (1:ℚ) else 0)

def bits {n : ℕ} (S : Finset (Fin n)) := List.ofFn fun i => decide (i ∈ S)

variable {n : ℕ} (C : Fin n → Fin n → ℚ)
local notation "T" => RowTable.ofMatrix (Matrix.of C)

theorem grow_eq (S : Finset (Fin n)) (k : ℕ) : grow T (bits S) k = bits (expand C S) := by
  rw [grow,RowTable.numRows_ofMatrix,List.map_range_eq_ofFn]
  apply congrArg List.ofFn
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [bits,List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,↓reduceDIte,
    Option.getD_some,decide_eq_true_eq,Bool.or_eq_true,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,expand,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨i,h,mem,edge⟩
    exact ⟨⟨i,h⟩,by simpa [h] using mem,by simpa [h] using edge⟩
  · rintro ⟨i,mem,edge⟩
    exact ⟨i.val,i.isLt,by simpa using mem,by simpa using edge⟩

theorem component_eq (x : Fin n) :
    component T x.val = List.ofFn fun i => if i ∈ capacityComponent C x then (1:ℚ) else 0 := by
  have eq (k : ℕ) :
      (List.range k).foldl (grow T) (mark n x.val) = bits (explore C x k) := by
    induction k with
    | zero => simp [mark,List.map_range_eq_ofFn,bits,explore,Fin.val_inj]
    | succ k ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,ih,explore,grow_eq]; rfl
  simp [component,reach,eq,bits,capacityComponent,List.map_ofFn,Function.comp_def]

attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {A : α → RatTable} {x : α → ℕ}

@[fun_prop] theorem reach_polyTime (hA : ComputableInPolyTime A e RatTable.enc)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun a => reach (A a) (x a)) e (encList encBool) := by
  have hn : ComputableInPolyTime (fun a => (A a).numRows) e encUnary := by polytime
  have size := hn.polyBounded
  refine (ComputableInPolyTime.foldlWith_spec
    (encA := encUnary) (encB := encList encBool)
    (list := fun a => List.range (A a).numRows) (init := fun a => mark (A a).numRows (x a))
    (step := grow) hA (by polytime) (by polytime [mark]) (by polytime [grow])
    (fun a _ s => s.length = (A a).numRows) (by simp [mark]) (by simp [grow])
    (size := fun a => (A a).numRows * 3) (by growth_poly) ?_).1
  intro a _ s _ len
  exact (length_encList_le encBool s (b := 1) (fun _ _ => le_rfl)).trans (by rw [len])

@[fun_prop] theorem component_polyTime (hA : ComputableInPolyTime A e RatTable.enc)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun a => component (A a) (x a)) e (encList encRat) := by
  polytime [component]

end SC.Solver.Free
