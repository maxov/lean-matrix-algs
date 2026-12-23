import Algorithms.Laplacian.Resistance.Batch
import Computation.Random.Sampling.Words.Layout
import Mathlib.Tactic.FinCases

/-!
# Random demand tables on the shared-buffer model

The word source draws one independent fair bit per edge and row. The algebraic
consumer starts with the graph, tolerance and row count in the prefix. It
returns the dense demand table through halt. The ratio W enters the analysis
and the clock budget only.
-/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w : ℕ} {G : Graph n m} {ε W δ : ℝ}

def signLayout (r m : ℕ) : Words.Layout (r*m) 1 (Fin r → Fin m → Bool) :=
  Words.Layout.rows r (Words.Layout.bits (Equiv.refl (Fin m)))

theorem signLayout_at {t : Words.State} (G : Graph n m) (ε : ℝ)
    (h : Words.Written (tapeBase m) (r*m) 1 (Words.start (tapeBase m) (r*m) 1) t)
    (i : Fin r) :
    BitRow (Words.shared (batchInput G ε r) t) (tapeBase m+i.val*m)
      (signLayout r m (Words.words (tapeBase m) (r*m) 1 t) i) := by
  intro e
  have gap : (batchInput G ε r).length ≤ tapeBase m := by
    rw [batch_length,tapeBase]
    omega
  let j := finProdFinEquiv (i,e)
  have eq : tapeBase m+i.val*m+e.val = tapeBase m+j.val := by
    change _ = tapeBase m+(e.val+m*i.val)
    ring
  rw [eq,Words.buffer_at gap h j]
  change Sum.inl (β := ℝ) (Words.words (tapeBase m) (r*m) 1 t j).val =
    .inl (finTwoEquiv (Words.words (tapeBase m) (r*m) 1 t j)).toNat
  generalize Words.words (tapeBase m) (r*m) 1 t j = u
  fin_cases u <;> rfl

def batchWidth (n m r : ℕ) (W ε : ℝ) :=
  Cslib.WordRAM.logWidth 8 (n+m+r+r*(n+m)+prepareBits W ε+64)

def batchClient (G : Graph n m) (r : ℕ) (W ε : ℝ) : Words.Client 24 where
  front := batchInput G ε r
  program := batch.program 23
  fuel := batchCost n m r W ε + 1
  base := tapeBase m
  count := r*m
  bits := 1

private theorem capacity (hw : batchWidth n m r W ε ≤ w) :
    2^10 ≤ 2^w ∧ n < 2^w ∧ r < 2^w ∧ batchEnd n m r < 2^w ∧ prepareBits W ε+1 < 2^w := by
  have cap := (space_of_width hw).2
  rw [Nat.mul_add r] at cap
  unfold batchEnd batchBase tapeBase COO.width COO.height COO.weights COO.columns
  omega

theorem batch_fits (G : Graph n m) (hw : batchWidth n m r W ε ≤ w) :
    InputFits w (batchInput G ε r) := by
  obtain ⟨_,hn,hr,room,_⟩ := capacity hw
  unfold batchEnd batchBase tapeBase at room
  refine ⟨by rw [batch_length]; omega,?_⟩
  intro x hx
  change x ∈ (Edges.graphEnc.encode ⟨n,m,G⟩ ++ [Sum.inr (α := ℕ) ε]) ++
    [Sum.inl (β := ℝ) r] at hx
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with (h|rfl)|rfl
  · exact (Edges.graph_fits G hn (by omega)).2 x h
  · rfl
  exact decide_eq_true hr

/-- On every tape, including tapes outside the desired statistical event,
the program halts within the same budget. It uses just the prepared graph,
the bit tape and the returned matrix. -/
theorem batch_run (he : 0 < ε) (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (hw : batchWidth n m r W ε ≤ w) {t : Words.State}
    (h : Words.Written (tapeBase m) (r*m) 1 (Words.start (tapeBase m) (r*m) 1) t) :
    let c := batchClient G r W ε
    let σ := signLayout r m (Words.words (tapeBase m) (r*m) 1 t)
    WritesIn w batch (c.entry t).data (Set.Iio (batchEnd n m r)) ∧
    ∃ k, ExecutesSlice w c.program (c.entry t)
      (Dense.tableEnc.encode (batchResult G ε σ)) k ∧ k ≤ c.fuel := by
  obtain ⟨wide,hn,hr,room,precision⟩ := capacity hw
  obtain ⟨_,⟨k,hk,run⟩,writes,result,_⟩ := batch_spec he ratio
    (s := Words.shared (batchInput G ε r) t) rfl (Words.front_slice _ _)
    (signLayout_at G ε h) hr hn room precision
  have pc : batch.size < 2^10 := by decide
  exact ⟨writes,_,result.halt run (pc.trans_le wide),Nat.add_le_add_right hk 1⟩

/-- Transfer any event on the computed dense table to the actual random
execution. The total charge includes word generation and both halts. -/
theorem batch_guarantee (he : 0 < ε) (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (hw : batchWidth n m r W ε ≤ w) (ok : Dense.Mat r n → Prop)
    (law : Random.mean (fun σ : Fin r → Fin m → Bool =>
      Random.miss (ok (demands G ε σ))) ≤ δ) :
    (batchClient G r W ε).Guarantee .word w
      (6*(r*m)+3 + (batchCost n m r W ε+1)) (r*m) δ
      (fun output => ∃ A, output = Dense.tableEnc.encode ⟨r,n,A⟩ ∧ ok A) := by
  obtain ⟨wide,_,_,room,_⟩ := capacity hw
  unfold batchEnd batchBase at room
  refine Words.Client.verify _ _
    (by change tapeBase m+r*m < 2^w; omega)
    (by change 2^1 < 2^w; omega) le_rfl (by change 1*(r*m) ≤ r*m; simp)
    (fun x => ok (demands G ε (signLayout r m x))) ?_ ?_
  · exact (Random.mean_equiv (signLayout r m) (fun _ => rfl)).trans_le law
  intro t h good
  obtain ⟨_,k,run,bound⟩ := batch_run he ratio hw h
  exact ⟨_,k,run,bound,_,rfl,good⟩

end GraphAlgorithms.Graph.Resistance
