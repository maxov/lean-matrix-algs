import Algorithms.Laplacian.Resistance.Bounds
import Algorithms.Laplacian.Resistance.Output
import Algorithms.Laplacian.Resistance.Parameters
import Computation.Random.Online.Pipeline

/-! The all-pairs sketch, from the ordinary initialized state to a returned
table and scale. The same event covers every query on the returned data.
Timeout, a failed elimination and inaccurate estimates all count as failure. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim Elim.Accelerated RAMLib RAMLib.Algebraic
open RAMLib.Online RAMLib.Online.Flat Cslib Cslib.GenericRAM.Algebraic
variable {n m r w v K Y : ℕ} {G : Graph n m} {ε W : ℝ} {wide : 2^1 < 2^v}

def finishPairs (n m r K Y : ℕ) : Block 32 :=
  .seq (afterPrep (batchEnd n m r) n m r K Y) (.cpu storeScale)

def allPairs (n m r K Y : ℕ) : Block 32 :=
  .seq (.cpu preprocess) (finishPairs n m r K Y)

def start (G : Graph n m) (ε : ℝ) (r : ℕ) : State 32 :=
  (0,(GenericRAM.State.initList (M := real) (.inl 0) (batchInput G ε r)).data)

def returned (h : G.PositiveConnected) (r v : ℕ) (ε : ℝ) (x : Exit 32) :=
  ∃ A : Dense.Mat r n, x.1 = x.2.regs 23 ∧ slice 23 answerEnc v (answer G A) x.2 ∧
    ∀ u j, |estimate A u j / G.unitWeight - value h u j| ≤ ε * value h u j

theorem finishPairs_bound {pc H : ℕ} {c : Block 32} {x : BatchState} (h : G.PositiveConnected) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y)
    (space : Allocation n m r K Y (batchEnd n m r) w v)
    (count : r = rows (n^2) K Y) (fit : c.size < 2^v) (wide : 2^1 < 2^v)
    (place : Placed (Source.coin v wide) (c.program 23) pc (finishPairs n m r K Y))
    (last : pc+(finishPairs n m r K Y).size = c.size)
    (data : GenericRAM.OutputsSlice x.mem 0 (preparedEnc.encode (prepared G ε))) :
    Bound (step (Source.coin v wide) (c.program 23)) (failureScore (returned h r v ε)) (pc,x)
      H (afterCost n m r K Y + 18) (5/K) := by
  subst r
  let r := rows (n^2) K Y
  let P := returned h r v ε
  let f := fun (z : Store (n+1)) (σ : Fin r → Fin m → Bool) =>
    Random.miss (∀ u j, |estimate (table G z Y ε σ) u j / G.unitWeight - value h u j| ≤
      ε * value h u j)
  let src := Source.coin v wide
  have check : Bound (step src (c.program 23)) (failureScore P) (pc,x) H (afterCost n m r K Y + 18)
      (bounded G.inUnits K (failure h K Y ε)) := by
    refine afterPrep_spec (T := 18) space place.left data rfl f ?_
    intro z σ a solved
    have big := space.large
    have pos := Nat.two_pow_pos w
    obtain ⟨t,save,out⟩ := storeScale_spec solved (by unfold batchBase tapeBase; omega)
      (by omega : n < 2^v) space.rows (by change batchEnd n m r < 2^v; unfold r; omega)
    refine Bound.deadline (Bound.cpu (T := 1) place.right save.within ?_) rfl
    unfold f Random.miss
    split
    · rename_i good
      have post : P (t.regs 23,t) := ⟨_,rfl,out,good⟩
      have valid : real.validMove v (t.regs 23) = true := by
        obtain ⟨_,eq,le,_⟩ := out
        rw [eq]
        exact decide_eq_true le
      rw [Nat.add_assoc]
      change Bound _ _ (pc+(finishPairs n m r K Y).size,t) _ _ _
      rw [last]
      exact c.finish (s := src) (H := H) 23 fit post rfl valid
    exact Bound.late rfl
  exact check.mono le_rfl le_rfl (estimate_bits h hk he small inv)

theorem allPairs_suffix {pc : ℕ} {c : Block 32} {x : BatchState} (h : G.PositiveConnected) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (space : Allocation n m r K Y (batchEnd n m r) w v)
    (count : r = rows (n^2) K Y) (fit : c.size < 2^v) (wide : 2^1 < 2^v)
    (place : Placed (Source.coin v wide) (c.program 23) pc (allPairs n m r K Y))
    (last : pc+(allPairs n m r K Y).size = c.size)
    (data : GenericRAM.OutputsSlice x.mem 0 (batchInput G ε r)) :
    let prog := c.program 23
    let fuel := onlineCost n m r K Y W ε + 18
    (Online.run (step (Source.coin v wide) prog) fuel (pc,x)).expectReal
      (fun z => z.result.elim 1 (fun a => Random.miss (returned h r v ε a))) ≤ 5 / K := by
  have cap := space.large
  have pos := Nat.two_pow_pos w
  unfold batchEnd batchBase at cap
  obtain ⟨a,run,_,input⟩ := preprocess_spec he ratio data (by omega : n < 2^v) (by omega)
  let B := onlineCost n m r K Y W ε + 18
  have tail := finishPairs_bound (H := B) h hk he small inv space count fit wide place.right
    (by simpa only [allPairs,Block.size,Nat.add_assoc] using last) input
  have check := (Bound.cpu place.left run tail).deadline rfl
  dsimp only
  rw [← failureScore_cost]
  exact check.le B le_rfl (fun _ => by unfold B onlineCost; omega)

theorem allPairs_event (h : G.PositiveConnected) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (space : Allocation n m r K Y (batchEnd n m r) w v)
    (count : r = rows (n^2) K Y) (fit : (allPairs n m r K Y).size < 2^v) (wide : 2^1 < 2^v) :
    let prog := (allPairs n m r K Y).program 23
    let fuel := onlineCost n m r K Y W ε + 18
    (Online.run (step (Source.coin v wide) prog) fuel (start G ε r)).expectReal
      (fun z => z.result.elim 1 (fun a => Random.miss (returned h r v ε a))) ≤ 5 / K := by
  refine allPairs_suffix (pc := 0) (x := (start G ε r).2) h hk he small inv ratio space count
    fit wide (Placed.top _ _ fit) (zero_add _) ?_
  exact GenericRAM.State.outputsSlice_initList (M := real) (r := 32) (.inl 0) _ rfl

theorem allPairs_size (n m r K Y : ℕ) : (allPairs n m r K Y).size < 2^20 := by
  change (allPairs 0 0 0 0 0).size < 2^20
  decide

end GraphAlgorithms.Graph.Resistance
