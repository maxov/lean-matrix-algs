import Applications.Cut.Uniform.Solver.Walk.Call
import Applications.Cut.Uniform.Trials.Decoder.Online

/-! Generate the walk solver's reusable supply before drawing the
independent Gaussian and Cauchy coordinates. Both tables stay resident. -/
noncomputable section
namespace UniformCut.RAM.Walk
open MatrixAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Online RAMLib.Online.Flat Observed Grid.Coordinates RateLoop
variable {n m k p w v q pc H T : ℕ} {s : Data 25} {prog : Program 25}
    {score : Score (Exit 25)} {wide : 2^1 < 2^v}

def size (n m k : ℕ) := Discrete.count n m (logCopies n k) k
def bits (n m k : ℕ) := Discrete.bits n m (logCopies n k) k
def probesAt (q n m k : ℕ) := q+size n m k+38
def endAt (q n m k p : ℕ) := probesAt q n m k+count n p

def fresh (q n m k p : ℕ) : Flat.Block 25 :=
  .seq (WordTable.generate sampler q (size n m k) (bits n m k))
    (Decoder.batch sampler (q+size n m k) n m p)

def freshTime (src : Online.Source) (n m k p : ℕ) :=
  5+WordTable.time src (size n m k) (bits n m k)+Decoder.batchTime src n m p

structure Batch (q p : ℕ) (s u : Data 25) (x : Pool n m k) (z : Draw (Fin n)) : Prop where
  table : ∀ i, u.mem (q+i.val) = .inl (x i).val
  probes : Cslib.GenericRAM.OutputsSlice u.mem (probesAt q n m k) (Decoder.output p z)
  frame : ∀ j, j < q ∨ endAt q n m k p ≤ j → u.mem j = s.mem j
  regs : ∀ j, persistent j → u.regs j = s.regs j

theorem fresh_spec (G : GraphAlgorithms.Graph n m)
    (place : Placed (Source.coin v wide) prog pc (fresh q n m k p))
    (hp : 0 < p) (fm : m < 2^w) (word : 2^width p < 2^w) (fit : count n p < 2^w)
    (ticket : 2^bits n m k < 2^w) (room : probesAt q n m k+2^w ≤ 2^v)
    (timed : score.deadline = true) (f : Adaptive.Tickets n m k → Draw (Fin n) → ℝ)
    (done : ∀ x z u, Batch q p s u x z →
      Bound (Flat.step (Source.coin v wide) prog) score (pc+(fresh q n m k p).size,u)
        H T (f (tickets G x) z)) :
    Bound (Flat.step (Source.coin v wide) prog) score (pc,s) H
      (freshTime (Source.coin v wide) n m k p+T)
      ((Sampler.binary.law G 1 (fun _ => one_pos) k).mean fun t => (probes n m p).mean (f t)) := by
  unfold probesAt at room
  have run := WordTable.generate_spec (x := s) (H := H) (v := score)
    (T := Decoder.batchTime (Source.coin v wide) n m p+T) place.left (by omega) (by omega)
    (fun x => (probes n m p).mean (f (tickets G x))) (by
      intro x d table
      apply Decoder.batch_spec (s := d) place.right hp fm word fit room timed
      intro z u batch
      have fixed : ∀ j, persistent j → ∀ i, sampler i ≠ j := by unfold persistent; decide
      have result : Batch q p s u x z := by
        refine ⟨?_,batch.cells,?_,fun j hj =>
          (batch.regs j (fixed j hj)).trans (table.regs j (fixed j hj))⟩
        · intro i
          have hi : i.val < size n m k := i.isLt
          exact (batch.frame _ (.inl (by omega))).trans (table.cells i)
        intro j hj
        unfold endAt probesAt at hj
        exact (batch.frame j (by omega)).trans (table.frame j (by omega))
      simpa only [fresh,Flat.Block.size,Nat.add_assoc] using done _ _ _ result)
  have zero (i j) : score.pay i j = 0 := by
    simp [Score.pay,(score.limited timed).1,(score.limited timed).2.1]
  rw [zero,zero_add] at run
  rw [freshTime,Nat.add_assoc]
  exact run

end UniformCut.RAM.Walk
