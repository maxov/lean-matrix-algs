import Algorithms.Matrix.Indexed.Inflate
import Algorithms.Matrix.Indexed.PairTable
import Algorithms.Matrix.Sparse.Compress
import Algorithms.Matrix.Indexed.MarkCompact
import Algorithms.Matrix.Order.WeightedSplit
import Algorithms.Matrix.Sparse.Theory.Stream
import Algorithms.Matrix.Order.Theory.Weighted
import Algorithms.Matrix.Indexed.Compact

/-! Tied keys, zero weight, repeated labels and cancellation. -/
noncomputable section
namespace MatrixAlgorithms
open Finset MatrixAlgorithms.Order

example (a : ℝ) (w : Fin 3 → ℝ) (zero : w 0 = 0) (x : w 1 = 1) (y : w 2 = 1) :
    (quantile (fun _ => a) w univ 1).1 = a := by
  have nn (i : Fin 3) (_ : i ∈ univ) : 0 ≤ w i := by fin_cases i <;> norm_num [zero,x,y]
  obtain ⟨lo,hi,_⟩ := quantile_spec (fun _ => a) w univ 1 nn (by norm_num)
    (by norm_num [Fin.sum_univ_succ,zero,x,y])
  let z := (quantile (fun _ => a) w univ 1).1
  change (∑ v : Fin 3 with a < z, w v) ≤ 1 at lo
  change 1 ≤ ∑ v : Fin 3 with a ≤ z, w v at hi
  change z = a
  apply le_antisymm
  · by_contra! bad
    norm_num [bad,Fin.sum_univ_succ,zero,x,y] at lo
  by_contra! bad
  norm_num [bad.not_ge] at hi

example (a : ℝ) : (COO.scatter [a,0,-a] (fun _ => ()) id).1 () = 0 ∧
    (COO.scatter [a,0,-a] (fun _ => ()) id).2 = 3 := by
  simp [COO.scatter_spec,COO.scatter_cost]

example (v : Fin 3 → ℝ) : Indexed.CompactRun univ (fun _ => ()) v 8 :=
  Indexed.compact_run _ _ _ le_rfl (by simp)


/-- Duplicate coordinates combine, a zero entry is retained and the
out-of-region record is discarded. -/
example (a b : ℝ) :
    let xs : List (Bool × Bool × ℝ) :=
      [(false,true,a),(true,false,7),(false,true,b),(false,false,0)]
    let A : Finset Bool := {false}
    let B : Finset Bool := univ
    (COO.restrictStream A B xs).length = 3 ∧
    (COO.ofStream A B xs).matrix (A.equivFin ⟨false,by simp [A]⟩)
      (B.equivFin ⟨true,by simp [B]⟩) = a+b := by
  dsimp only
  rw [COO.ofStream_entry]
  simp [COO.restrictStream,COO.total]

open Tournament

/-- The two moments tie, and one of the median keys has weight zero.
Only the key strictly below the median should be marked. -/
example :
    let d : Vec 4 := ![1,0,1,1]
    let x : Vec 4 := ![-1,0,0,1]
    ∃ j, Cslib.GenericRAM.ExecutesSlice (M := Cslib.GenericRAM.Algebraic.real) 8 (splitSides.program 0)
      (.initList (.inl 0) (MatrixAlgorithms.Vector.pairEnc.encode ⟨4,d,x⟩))
      (vectorEnc.encode [1,0,0,0]) j ∧ j ≤ splitTime 4 := by
  let d : Vec 4 := ![1,0,1,1]
  let x : Vec 4 := ![-1,0,0,1]
  have nn (i) : 0 ≤ d i := by fin_cases i <;> norm_num [d]
  have mass : ∑ i, d i = 3 := by norm_num [Fin.sum_univ_succ,d]
  have median : lower x d = 0 := by
    rw [lower,mass]
    symm
    apply quantile_of_crossing x d (fun i _ => nn i) (by norm_num) (by rw [mass]; norm_num)
    all_goals norm_num [sum_filter,Fin.sum_univ_succ,d,x]
  have tie : score x d 0 = 0 := by norm_num [score,contribution,Fin.sum_univ_succ,d,x]
  have mask : List.ofFn (splitMask x d) = [1,0,0,0] := by
    simp only [splitMask,median,tie]
    norm_num [side,List.ofFn_succ,x]
  obtain ⟨j,run,cost⟩ := split_program (w := 8) (by decide) (by decide) nn
    (by rw [mass]; norm_num) x
  rw [mask] at run
  exact ⟨j,run,cost⟩


/- Split between two live sentinels, leaving the keys and the gap intact. -/
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Kernel in
example {s : D} {x d : Vec 4} (head : Bounds s 4) (zero : s.regs 0 = .inl 0)
    (left : s.regs 4 = .inl 10) (right : s.regs 5 = .inl 15)
    (weights : Holds s 10 d) (keys : Holds s 15 x)
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < ∑ i, d i) :
    ∃ t, ExecWithin (M := real) 8 splitAt s t (splitTime 4-6) ∧ Holds t 10 (splitMask x d) ∧
      Holds t 15 x ∧ t.mem 14 = s.mem 14 ∧ t.mem 36 = s.mem 36 := by
  obtain ⟨t,go,out,_,fr⟩ := splitAt_spec (w := 8) head zero left right weights keys
    (by decide) (by decide) (by decide) nn pos
  exact ⟨t,go,out,fun i => (fr _ (by omega) (by omega)).trans (keys i),
    fr 14 (by decide) (by decide),fr 36 (by decide) (by decide)⟩

open Indexed.Mark

/-- The second level reuses the first level's buffer. Both equalities
must leave the flags alone, including a flag set before the scan. -/
example :
    let levels : List (Indexed.Mark.Level 4) :=
      [⟨2,![0,0,1,1],![2,2],by decide⟩,⟨1,fun _ => 0,![5],by decide⟩]
    Cslib.GenericRAM.ExecutesSlice (M := Cslib.GenericRAM.Algebraic.real) 8
      (Indexed.Mark.scan.program 18)
      (.initList (.inl 0) (input ![1,2,1,1] ![0,0,0,1] 1 levels))
      (vectorEnc.encode [1,1,0,1]) 280 := by
  let ls : List (Indexed.Mark.Level 4) :=
    [⟨2,![0,0,1,1],![2,2],by decide⟩,⟨1,fun _ => 0,![5],by decide⟩]
  have mask : List.ofFn (ls.foldl (Indexed.Mark.Level.apply ![1,2,1,1] 1) ![0,0,0,1]) =
      [1,1,0,1] := by
    norm_num [ls,Indexed.Mark.Level.apply,mark,Kernel.scattered,List.ofFn_succ,Fin.sum_univ_succ]
  have run := scan_program (w := 8) (ls := ls) le_rfl
    (by simp [limit,ls]) ![1,2,1,1] ![0,0,0,1] 1
  rw [mask] at run
  exact run

-- Explicit zeros disappear. Equal coordinates that cancel still have
-- distinct source positions in the compact array.
private def cancel : COO 1 1 4 := ⟨fun _ => 0,fun _ => 0,![0,2,0,-2]⟩

example : Indexed.Select.Selection cancel.value ![1,3] ∧
    (cancel.retain ![1,3]).matrix = cancel.matrix := by
  suffices h : Indexed.Select.Selection cancel.value ![1,3] from ⟨h,cancel.compress_matrix h⟩
  norm_num [Indexed.Select.Selection, Indexed.Select.selected, Indexed.Select.keep,
    cancel,List.ofFn_succ,List.finRange_succ]

example : Indexed.Select.selected (0 : Vec 3) = [] := by
  simp [Indexed.Select.selected,Indexed.Select.keep]

-- The reserved row can occur in the middle of the stream. The two
-- signs retain the input order and share a source key.
open Indexed.PairRows in
example (b : ℝ) :
    let xs : List (Fin 3 × Fin 2) := [(2,0),(0,1),(1,1)]
    Output.matrix.cells b xs =
      [.inl 4,.inl 2,.inl 3,.inl 0,.inl 1,
       .inl 4,.inl 0,.inl 0,.inl 1,.inl 1,
       .inl 4,.inr (-b),.inr b,.inr (-b),.inr b] ∧
    Output.keys.cells b xs = [.inl 2,.inl 2,.inl 1,.inl 1] := ⟨rfl,rfl⟩

open Indexed.PairRows in
example (b : ℝ) :
    let xs : List (Fin 1 × Fin 1) := [(0,0)]
    Output.matrix.cells b xs = [.inl 0,.inl 0,.inl 0] ∧
    Output.keys.cells b xs = [] := ⟨rfl,rfl⟩

section
open Indexed.Select Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

-- A zero in the middle does not advance the compact input.
example {s : D} (one : s.regs 1 = .inl 1) (zero : s.regs 11 = .inr 0)
    (cur : s.regs 3 = .inl 0) (stop : s.regs 7 = .inl 3)
    (src : s.regs 5 = .inl 6) (dst : s.regs 4 = .inl 3)
    (bits : OutputsSlice s.mem 0 [.inr 3,.inr 0,.inr 4])
    (data : OutputsSlice s.mem 6 [.inr 4,.inr 5]) :
    ∃ t, ExecWithin (M := real) 4 inflate s t 32 ∧
      OutputsSlice t.mem 3 [.inr 4,.inr 0,.inr 5] ∧ Kernel.Outside s t 3 3 := by
  have run := inflate_spec (xs := [3,0,4]) (mask := id) (f := fun x => x+1) (w := 4)
    one zero cur stop src dst bits (by norm_num [compact,Indexed.Select.fields] at data ⊢; exact data)
    (by decide) (by decide) (by norm_num [compact,Indexed.Select.fields])
  norm_num [Indexed.Select.fields,padded] at run ⊢
  exact run

-- No compact entries are required when all mask entries are zero.
example {s : D} (one : s.regs 1 = .inl 1) (zero : s.regs 11 = .inr 0)
    (cur : s.regs 3 = .inl 0) (stop : s.regs 7 = .inl 3)
    (src : s.regs 5 = .inl 7) (dst : s.regs 4 = .inl 3)
    (bits : OutputsSlice s.mem 0 [.inr 0,.inr 0,.inr 0]) :
    ∃ t, ExecWithin (M := real) 3 inflate s t 32 ∧
      OutputsSlice t.mem 3 [.inr 0,.inr 0,.inr 0] ∧ Kernel.Outside s t 3 3 := by
  have run := inflate_spec (xs := [(),(),()]) (mask := fun _ => 0) (f := fun _ => 1) (w := 3)
    one zero cur stop src dst bits (by simp [compact,Indexed.Select.fields,OutputsSlice])
    (by decide) (by decide) (by norm_num [compact,Indexed.Select.fields])
  simpa [Indexed.Select.fields,padded] using run

end

end MatrixAlgorithms
