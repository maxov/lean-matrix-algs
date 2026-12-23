import Algorithms.Cut.Uniform.Trials.Decoder.Resident
import Algorithms.Cut.Uniform.Trials.Decoder.Cost
import Algorithms.Machine.Randomness.Online.WordTable

/-! Fresh fair-bit probe batches on the caller's machine. The decoder
uses six of the nine registers already used by the bit generator. -/
noncomputable section
namespace UniformCut.Grid.Coordinates.Decoder
open RAMLib RAMLib.Online RAMLib.Online.Flat Observed
variable {n m r w v p l pc H T : ℕ} {a : Fin 9 ↪ Fin l} {s : Data l}
    {prog : Program l} {score : Score (Exit l)} {wide : 2^1 < 2^v}

def batch (a : Fin 9 ↪ Fin l) (p n m r : ℕ) : Flat.Block l :=
  .seq (WordTable.generate a (p+38) (count n r) (width r))
    (.cpu (resident (WordTable.slots a) p n m r))

def batchTime (src : Source) (n m r : ℕ) :=
  5+WordTable.time src (count n r) (width r)+(10*cost n m r+2)

structure Written (a : Fin 9 ↪ Fin l) (p r : ℕ) (s t : Data l) (z : Draw (Fin n)) : Prop where
  cells : Cslib.GenericRAM.OutputsSlice t.mem (p+38) (output r z)
  frame : ∀ j, j < p ∨ p+38+count n r ≤ j → t.mem j = s.mem j
  regs : ∀ j, (∀ i, a i ≠ j) → t.regs j = s.regs j

theorem batch_spec (place : Placed (Source.coin v wide) prog pc (batch a p n m r))
    (hr : 0 < r) (fm : m < 2^w) (bits : 2^width r < 2^w) (fit : count n r < 2^w)
    (room : p+38+2^w ≤ 2^v) (timed : score.deadline = true)
    (f : Draw (Fin n) → ℝ) (done : ∀ z t, Written a p r s t z →
      Bound (Flat.step (Source.coin v wide) prog) score (pc+(batch a p n m r).size,t) H T (f z)) :
    Bound (Flat.step (Source.coin v wide) prog) score (pc,s) H
      (batchTime (Source.coin v wide) n m r+T) ((probes n m r).mean f) := by
  have free (i j) : score.pay i j = 0 := by
    simp [Score.pay,(score.limited timed).1,(score.limited timed).2.1]
  have run := WordTable.generate_spec (x := s) (H := H) (v := score) (T := 10*cost n m r+2+T)
    place.left (by omega) (by omega) (fun x => f (read m r (layout n r x))) (by
      intro x u drawn
      obtain ⟨t,go,out,fr,regs⟩ := resident_spec (a := WordTable.slots a)
        (s := u) x hr fm bits fit room drawn.cells
      have ok : Written a p r s t (read m r (layout n r x)) :=
        ⟨out,fun j hj => (fr j hj).trans (drawn.frame j (by omega)),
          fun j hj => (regs j (fun i => hj (Registers.initial
            (show 6 ≤ 9 by decide) i))).trans (drawn.regs j hj)⟩
      rw [← zero_add (f _),← free (10*cost n m r+2) 0]
      apply Bound.cpu place.right go
      simpa only [batch,Flat.Block.size,Nat.add_assoc] using done _ _ ok)
  have law : Random.mean (fun x => f (read m r (layout n r x))) = (probes n m r).mean f :=
    Random.mean_equiv (layout n r) (g := fun z => f (read m r z)) (fun _ => rfl)
  rw [free,zero_add,law] at run
  rw [batchTime,Nat.add_assoc]
  exact run

theorem batchTime_le (wide : 2^1 < 2^v) (n m r : ℕ) :
    batchTime (Source.coin v wide) n m r ≤ 10*total n m r := by
  have h := WordTable.time_le wide (count n r) (width r)
  unfold batchTime total Coordinates.time
  omega

end UniformCut.Grid.Coordinates.Decoder
