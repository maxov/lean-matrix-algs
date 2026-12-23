import Algorithms.Laplacian.Resistance.AllPairs
import Computation.Random.Online.Space
import Computation.Random.Online.WordLimit
import Computation.Random.Online.Between

/-! A costed all-pairs resistance table. The same successful output works
for every pair, even if chosen adaptively. Account for every fair bit,
including partial executions, independently of the accuracy event. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim Elim.Accelerated Elim.Incidence RAMLib RAMLib.Algebraic
open RAMLib.Online RAMLib.Online.Flat Cslib Cslib.GenericRAM.Algebraic
variable {n m r w v K Y pc h T : ℕ} {G : Graph n m} {ε W : ℝ} {wide : 2^1 < 2^v}
    {prog : Program 32} {s : BatchState}

theorem draws_limit (space : Allocation n m r K Y h w v)
    (place : Placed (Source.coin v wide) prog pc (afterPrep h n m r K Y))
    (done : ∀ t, QueryLimit (step (Source.coin v wide) prog)
      (pc+(tickets h n m K).size+(signs m r).size,t) T) :
    QueryLimit (step (Source.coin v wide) prog) (pc,s) (bitCount n m r K+T) := by
  obtain ⟨room,fit⟩ := space.ticketSpace
  rw [bitCount,Nat.add_assoc]
  refine WordTable.generate_limit place.left room fit ?_
  intro _ z _
  rw [← Nat.one_mul (r*m)]
  exact WordTable.generate_limit place.right.left space.signSpace.1 wide (fun _ y _ => done y)

private theorem quiet_pair {k : ℕ} (u a b : Block k) (c d : CPU k) (out : Fin k) :
    Quiet ((u.seq ((a.seq (b.seq (.cpu c))).seq (.cpu d))).program out) (u.size+a.size+b.size) := by
  intro j le item get
  simp only [Block.program,Block.emit,Block.size,zero_add,List.append_assoc] at get
  rw [List.getElem?_append_right (by simp only [Block.length]; omega),
    List.getElem?_append_right (by simp only [Block.length]; omega),
    List.getElem?_append_right (by simp only [Block.length]; omega)] at get
  have mem := List.mem_of_getElem? get
  simp only [List.mem_append,List.mem_map,List.mem_singleton] at mem
  rcases mem with ⟨o,ho,rfl⟩|⟨o,ho,rfl⟩|rfl
  · exact ⟨o,rfl,targetsFrom_assemble c le_rfl ho⟩
  · exact ⟨o,rfl,targetsFrom_assemble d (by omega) ho⟩
  exact ⟨_,rfl,trivial⟩

theorem allPairs_limit (G : Graph n m) (space : Allocation n m r K Y (batchEnd n m r) w v)
    (fit : (allPairs n m r K Y).size < 2^v) (wide : 2^1 < 2^v) :
    QueryLimit (step (Source.coin v wide) ((allPairs n m r K Y).program 23))
      (start G ε r) (bitCount n m r K) := by
  have place := Placed.top (s := Source.coin v wide) (allPairs n m r K Y) 23 fit
  rw [← Nat.add_zero (bitCount n m r K)]
  have ok (a : CPU 32) : Preserves (Source.coin v wide) (fun _ => True) a := by
    induction a <;> simp_all only [Preserves,true_and,implies_true]
  refine (ok preprocess).queryLimit place.left trivial ?_
  intro y _
  refine draws_limit space place.right.left ?_
  intro t
  exact (quiet_pair _ _ _ _ _ _).queryLimit (by simp [Block.size])

theorem fits_of_allocation (G : Graph n m) (space : Allocation n m r K Y h w v) :
    InputFits v (batchInput G ε r) := by
  have cap := space.large
  have pos := Nat.two_pow_pos w
  have room := space.gap
  unfold batchEnd batchBase tapeBase at room
  refine ⟨by rw [batch_length]; omega,?_⟩
  intro x hx
  change x ∈ (Edges.graphEnc.encode ⟨n,m,G⟩ ++ [Sum.inr (α := ℕ) ε]) ++
    [Sum.inl (β := ℝ) r] at hx
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with (g|rfl)|rfl
  · exact (Edges.graph_fits G (by omega) (by omega)).2 x g
  · rfl
  exact decide_eq_true space.rows

/-- With inverse confidence K and any integer Y bounding the inverse
tolerance, the stochastic RAM builds a reusable relative-error sketch.
The clock covers the two generators and halting. The independent bit bound
applies to every possible clock, even beyond the accuracy deadline. -/
theorem allPairs_run (h : G.PositiveConnected) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (count : r = rows (n^2) K Y) (hw : width n m r K Y (batchEnd n m r) ≤ v) :
    let src := Source.coin v (allocation le_rfl hw).2.2
    let prog := (allPairs n m r K Y).program 23
    let fuel := onlineCost n m r K Y W ε + 18
    let x := start G ε r
    let run := Online.run (step src prog) fuel x
    InputFits v (batchInput G ε r) ∧ (allPairs n m r K Y).size < 2^v ∧
      fuel ≤ 80000000 * near n m r K Y W ε ∧ Workspace src prog x fuel (fuel+9) ∧
      OracleComp.QueriesSatisfy (· = 1) run ∧ (∀ z ∈ run.support, z.time ≤ fuel) ∧
      QueryLimit (step src prog) x (bitCount n m r K) ∧
      bitCount n m r K ≤ 700000*(cubic n m K*levels (m+n) K)+r*m ∧
      run.expectReal (fun z => z.result.elim 1 (fun a => Random.miss (returned h r v ε a))) ≤
        5 / K := by
  obtain ⟨space,_,wide⟩ := allocation le_rfl hw
  have large : 20 ≤ v := by unfold width factorWidth at hw; omega
  have fit := (allPairs_size n m r K Y).trans_le (Nat.pow_le_pow_right (by decide) large)
  exact ⟨fits_of_allocation G space,fit,onlineCost_le ..,workspace _ _ _ _,allowed (s := Source.coin v wide) _ _ _,
    (fun z hz => (within _ _ _ z hz).1),allPairs_limit G space fit wide,bitCount_le ..,
    allPairs_event h hk he small inv ratio space count fit wide⟩

end GraphAlgorithms.Graph.Resistance
