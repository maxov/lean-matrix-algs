import Algorithms.Laplacian.Resistance.Compile
import Algorithms.Laplacian.Resistance.AllPairs

/-! Compute the real tolerance and the number of signed probes from
integer accuracy and confidence words. The two request slots become
the arguments of the all-pairs program. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Request.Dimensions
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Elim Elim.Accelerated
variable (d : Dimensions) {w : ℕ}

def count := rows (d.n^2) d.K d.Y
def tolerance : ℝ := 1/d.Y

theorem count_word : Word bank count := by
  obtain ⟨hn,_,hk,hy⟩ := args
  unfold count rows levels
  parameter_arith

def schedule : BatchCode :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 4 (.word (COO.width d.m)))) <| .seq (.op (.const 15 (.word d.Y))) <|
  .seq (.op (.alu .toField 15 ![15])) <| .seq (.op (.alu .toField 13 ![1])) <|
  .seq (.op (.alu .div 13 ![13,15])) <|
  .seq (.op (.const 14 (.word d.count))) <| .seq (storeAt 13 10 4 0) (storeAt 14 10 4 1)

theorem schedule_template : Template bank schedule := by
  have hm := args.2.1
  have pos : Word bank (fun d => COO.width d.m) := by
    unfold COO.width COO.height COO.weights COO.columns
    parameter_arith
  exact .seq (.op _) (.seq (.op _) (.seq (.word _ pos) (.seq (.word _ args.2.2.2)
    (.seq (.op _) (.seq (.op _) (.seq (.op _) (.seq (.word _ count_word) (.fixed _))))))))

theorem schedule_spec (G : Graph d.n d.m) (hy : 0 < d.Y) (fit : d.Y < 2^w)
    (room : COO.width d.m+2 < 2^w) (hr : d.count < 2^w) :
    ∃ t, Exec w d.schedule (initialState 32 (request G d.K d.Y)) t 12 ∧
      OutputsSlice t.mem 0 (batchInput G d.tolerance d.count) := by
  have pos : (d.Y : ℝ) ≠ 0 := by positivity
  have one : 1 < 2^w := by omega
  refine ⟨_,thenDo 11 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 10 (exec_word one) <| thenDo 9 (exec_word (by omega : COO.width d.m < 2^w)) <|
    thenDo 8 (exec_word fit) <| thenDo 7 (exec_toField rfl fit) <|
    thenDo 6 (exec_toField rfl one) <| thenDo 5 (exec_div (x := ((1:ℕ):ℝ)) rfl rfl pos) <|
    thenDo 4 (exec_word hr) <|
    (exec_storeFieldAt (a := COO.width d.m) (i := 0) rfl rfl (by omega) (by decide)
      (x := ((1:ℕ):ℝ) / d.Y) rfl).seq
    (exec_storeWordAt (a := COO.width d.m) (i := 1) rfl rfl (by omega) (by decide) rfl hr),?_⟩
  obtain ⟨data,_⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨d.n,d.m,G⟩)
    (r := [.inl d.K,.inl d.Y]) (initial_slice (request G d.K d.Y))
  apply joinSlices (l := Edges.unitEnc.encode (⟨d.n,d.m,G⟩,d.tolerance))
    (r := [Sum.inl (β := ℝ) d.count])
  · apply joinSlices (l := Edges.graphEnc.encode ⟨d.n,d.m,G⟩)
      (r := [Sum.inr (α := ℕ) d.tolerance])
    · refine Record.keepSlice data ?_
      intro j _ hj
      rw [zero_add,graph_length] at hj
      simp [Data.write,Data.set,show j ≠ COO.width d.m by omega,show j ≠ COO.width d.m+1 by omega]
      rfl
    rw [graph_length,zero_add,outputsSlice_cons]
    exact ⟨by simp [Data.write,Data.set,tolerance],fun i hi => by simp at hi⟩
  rw [unit_length,zero_add,outputsSlice_cons]
  exact ⟨by simp [Data.write,Data.set],fun i hi => by simp at hi⟩

def build : Online.Flat.Block 32 :=
  .seq (.cpu d.schedule) (allPairs d.n d.m d.count d.K d.Y)

theorem uniform : Parameters.Uniform bank build :=
  .seq (.cpu schedule_template) (allPairs_uniform args.1 args.2.1 args.2.2.1 args.2.2.2)

def fuel (W : ℝ) := 12+(onlineCost d.n d.m d.count d.K d.Y W d.tolerance+18)

open Online Online.Flat in
theorem reference (G : Graph d.n d.m) (h : G.PositiveConnected) (hk : 0 < d.K)
    (hy : 0 < d.Y) {W : ℝ} (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    {u : ℕ} (space : Allocation d.n d.m d.count d.K d.Y (batchEnd d.n d.m d.count) u w)
    (prec : prepareBits W d.tolerance + 1 < 2^w) (fit : d.Y < 2^w)
    (code : d.build.size < 2^w) (two : 2^1 < 2^w) :
    (Trial.check d.build 23 (returned h d.count w d.tolerance) 0).risk (Source.coin w two)
      (d.fuel W) (0,initialState 32 (request G d.K d.Y)) ≤ 5/d.K := by
  let s := Source.coin w two
  let p := Trial.check d.build 23 (returned h d.count w d.tolerance) 0
  have place : Placed s p.code 0 d.build := Placed.top _ _ code
  have cap := space.large
  have pos := Nat.two_pow_pos u
  unfold batchEnd batchBase tapeBase at cap
  obtain ⟨x,run,data⟩ := d.schedule_spec G hy fit (by omega) space.rows
  have large : (1:ℝ) ≤ d.Y := by exact_mod_cast hy
  have he : 0 < d.tolerance := by unfold tolerance; positivity
  have small : d.tolerance ≤ 1 := (div_le_self (by norm_num) large)
  have inv : 1/d.tolerance ≤ d.Y := by simp [tolerance]
  rw [Trial.path _ (place.left.cpu run) (by unfold fuel; omega),Trial.check_zero]
  unfold fuel
  rw [Nat.add_sub_cancel_left]
  exact allPairs_suffix (c := d.build) h hk he small inv ratio space prec rfl code two
    place.right (by simp only [build,Flat.Block.size,zero_add]) data

end GraphAlgorithms.Graph.Resistance.Request.Dimensions
