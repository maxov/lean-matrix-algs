import Algorithms.Laplacian.Sparsification.Final
import Algorithms.Laplacian.Resistance.Request
import Computation.Algebraic.Literal

/-! Compute the sparsifier parameters and install the constant-tolerance
resistance schedule in place of the two input parameter words. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic GraphAlgorithms.Elim.Accelerated Resistance
variable {n m K Y w r : ℕ} {G : Graph n m}

export Resistance.Request (request request_fits initialState bankSlots measure measure_spec)

abbrev Dimensions := Resistance.Request.Dimensions

namespace Dimensions
abbrev size (d : Dimensions) := Request.Dimensions.size d
abbrev bank : Context Dimensions 4 := Request.Dimensions.bank
export Resistance.Request.Dimensions (args)
variable (d : Dimensions)

def count := probes d.m d.K
def requested := draws d.n d.m d.K d.Y
def scores := batchEnd d.n d.m d.count
def arena := firstTicket d.scores d.m

theorem count_word : Word bank count := probes_word args.2.1 args.2.2.1
theorem requested_word : Word bank requested :=
  draws_word args.1 args.2.1 args.2.2.1 args.2.2.2
theorem scores_word : Word bank scores := batchEnd_word args.1 args.2.1 count_word
theorem arena_word : Word bank arena := firstTicket_word scores_word args.2.1

theorem final_uniform : Parameters.Uniform bank
    (fun d => finalStage d.scores d.m d.requested d.K) :=
  finalStage_uniform scores_word args.2.1 requested_word args.2.2.1

end Dimensions

def schedule (m r : ℕ) : BatchCode :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 4 (.word (COO.width m)))) <| .seq (.op (.const 13 (.rational (1/2)))) <|
  .seq (.op (.const 14 (.word r))) <| .seq (storeAt 13 10 4 0) (storeAt 14 10 4 1)

theorem schedule_template :
    Template Dimensions.bank (fun d => schedule d.m d.count) := by
  have hm := Dimensions.args.2.1
  have hr := Dimensions.count_word
  have pos : Word Dimensions.bank (fun d => COO.width d.m) := by
    unfold COO.width COO.height COO.weights COO.columns
    parameter_arith
  exact .seq (.op _) (.seq (.op _) (.seq (.word _ pos) (.seq (.op _) (.seq (.word _ hr) (.fixed _)))))

theorem schedule_spec (G : Graph n m) (K Y : ℕ) (room : COO.width m+2 < 2^w) (rows : r < 2^w) :
    ∃ t, Exec w (schedule m r) (initialState 32 (request G K Y)) t 9 ∧
      OutputsSlice t.mem 0 (batchInput G (1/2) r) := by
  refine ⟨_,thenDo 8 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 6 (exec_word (by omega : COO.width m < 2^w)) <|
    thenDo 5 (exec_rational w (1/2)) <| thenDo 4 (exec_word rows) <|
    (exec_storeFieldAt (a := COO.width m) (i := 0) rfl rfl (by omega) (by decide)
      (x := (((1/2 : ℚ)):ℝ)) rfl).seq
    (exec_storeWordAt (a := COO.width m) (i := 1) rfl rfl (by omega) (by decide) rfl rows),?_⟩
  obtain ⟨data,_⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨n,m,G⟩)
    (r := [.inl K,.inl Y]) (initial_slice (request G K Y))
  apply joinSlices (l := Edges.unitEnc.encode (⟨n,m,G⟩,1/2)) (r := [Sum.inl (β := ℝ) r])
  · apply joinSlices (l := Edges.graphEnc.encode ⟨n,m,G⟩) (r := [Sum.inr (α := ℕ) (1/2)])
    · refine Record.keepSlice data ?_
      intro j _ hj
      rw [zero_add,graph_length] at hj
      simp [Data.write,Data.set,show j ≠ COO.width m by omega,show j ≠ COO.width m+1 by omega]
      rfl
    rw [graph_length,zero_add,outputsSlice_cons]
    exact ⟨by norm_num [Data.write,Data.set],fun i hi => by simp at hi⟩
  rw [unit_length,zero_add,outputsSlice_cons]
  exact ⟨by simp [Data.write,Data.set],fun i hi => by simp at hi⟩

end GraphAlgorithms.Graph.Sparsification.Machine
