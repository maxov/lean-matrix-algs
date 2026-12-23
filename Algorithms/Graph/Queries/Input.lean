import Algorithms.Graph.Queries.Batch
import Algorithms.Graph.FairFlow.Pipeline
import Algorithms.Graph.Energy.Encode

/-! Start from the ordinary graph encoding followed by the request vectors.
Before sampling, interleave the original edges and save the vectors above
the builder's writes. This retains loops and zero-capacity edges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Queries
open MatrixAlgorithms Kernel Indexed RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) {w p q r a x n k : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "enumV" => Fintype.equivFin V
variable [DecidableEq E]
local notation "B" => G.autoBits
local notation "K" => G.autoBits+1
local notation "Q" => G.hierarchyBase

def stage (m r count : ℕ) : Block :=
  .seq (Registers.rename (Registers.initial (by decide : 7 ≤ 24)) <|
    Record.Prefix.build r <| .seq
      (Record.Prefix.interleave m 1 (COO.columns m) (COO.weights m))
      (Record.Prefix.copy (COO.width m) count))
    (.op (.const 0 (.word 0)))

def stagingTime (m count : ℕ) := 20*m+7*count+13

section
variable {G} {xs : Cells}

omit [DecidableEq E] [DecidableEq V] in
theorem stream_spec (stored : OutputsSlice s.mem 0 G.rawCells)
    (sep : COO.width M ≤ r) (bound : r ≤ a) (dim : N < 2^w) (room : a < 2^w) :
    Record.Prefix.Writes (Encode.localData s) w r a
      (Record.Prefix.interleave M 1 (COO.columns M) (COO.weights M))
      (edgeStream G) (20*M+4) := by
  obtain ⟨cells,_⟩ := MatrixAlgorithms.split (l := G.indexed.cells) (r := [.inl N]) stored
  obtain ⟨_,u,v,c⟩ := COO.unpack_arrays (A := G.indexed.coords) cells
  simp only [zero_add] at u v c
  have out := Record.Prefix.interleave_spec (s := Encode.localData s)
    (x := fun i => .inl (G.indexed.src i).val) (y := fun i => .inl (G.indexed.dst i).val)
    (z := fun i => .inr (G.indexed.weight i)) (n := M) (a := 1)
    (b := COO.columns M) (c := COO.weights M) room bound
    (by unfold COO.width COO.height COO.weights COO.columns at sep; omega)
    (by unfold COO.width COO.height COO.weights at sep; omega)
    (by unfold COO.width COO.height at sep; omega) u v c (by
      intro i value h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact decide_eq_true ((G.indexed.src i).isLt.trans dim)
      · exact decide_eq_true ((G.indexed.dst i).isLt.trans dim)
      rfl)
  rw [edgeStream,Boundary.cells,endpoints,List.ofFn_eq_map,List.flatMap_map]
  exact out

omit [DecidableEq V] [DecidableEq E] in
theorem stage_spec (data : OutputsSlice s.mem 0 (G.rawCells ++ xs))
    (wide : 1 < 2^w) (dim : N < 2^w) (admit : Record.Valid w xs)
    (sep : COO.width M+xs.length ≤ r) (room : r+M*3+xs.length < 2^w) :
    ∃ t, ExecWithin w (stage M r xs.length) s t (stagingTime M xs.length) ∧
      t.regs 0 = .inl 0 ∧ OutputsSlice t.mem 0 G.rawCells ∧
      OutputsSlice t.mem r (edgeStream G) ∧ OutputsSlice t.mem (r+M*3) xs := by
  obtain ⟨graph,input⟩ := MatrixAlgorithms.split data
  rw [G.rawCells_length,zero_add] at input
  have packed := stream_spec graph (r := r) (by omega) (by omega) dim room
  have saved := Record.Prefix.copy_spec (s := Encode.localData s) (lo := r) room (by omega)
    sep rfl input admit
  obtain ⟨d,run,out,fr⟩ := Record.Prefix.build_spec (packed.seq saved) wide
    (by rw [List.length_append,edgeStream_length,Nat.add_assoc]) room
  obtain ⟨u,go,eq,_⟩ := Registers.invokeWithin (x := s) (by decide : 7 ≤ 24) run
  subst d
  have eqm : OutputsSlice u.mem r (edgeStream G ++ xs) := out
  obtain ⟨edges,stored⟩ := MatrixAlgorithms.split (s := u) eqm
  rw [edgeStream_length] at stored
  refine ⟨u.set 0 (.inl 0),(go.seq (exec_word (by omega : 0 < 2^w)).within).mono ?_,
    rfl,Record.keepSlice graph ?_,edges,stored⟩
  · unfold stagingTime
    omega
  intro j _ hi
  rw [G.rawCells_length] at hi
  exact fr j (.inl (by omega))

end

omit [DecidableEq V] [DecidableEq E] in
/-- After sampling the released sign area has space for one factor
per vertex and level, plus the boundary scanner's sentinel. -/
theorem before_rows : (K)*N < G.hierarchyBase := by
  have h : B*N ≤ signCount B N := by
    unfold signCount
    rcases Nat.eq_zero_or_pos B with e|pos
    · rw [e,zero_mul,zero_mul]
    have a := gameRounds_ge pos (confidence B B)
    have b : 0 < depth B := by unfold depth; omega
    apply Nat.mul_le_mul_left
    exact le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < gameRounds B (confidence B B)))
      (Nat.le_mul_of_pos_left _ b)
  rw [Nat.succ_mul]
  unfold hierarchyBase Traversal.rowsAt Incidences.limit Traversal.directory
  omega

end GraphAlgorithms.Congestion.Network.Queries
