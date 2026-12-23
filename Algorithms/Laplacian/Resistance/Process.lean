import Algorithms.Laplacian.Resistance.Build

/-! Consume the two independent tapes in shared memory. The program is
deterministic once the bits have been drawn. The successful execution
proof assumes only the two work limits on elimination. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim Elim.Accelerated RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w v h K Y : ℕ} {G : Graph n m} {s : BatchState}
    {x : Tape n m K} {σ : Fin r → Fin m → Bool} {ε W : ℝ}

def process (h n m K Y : ℕ) : BatchCode :=
  .seq (.op (.const 0 (.word 0))) <|
  .seq (Registers.rename (Registers.initial (by decide : 24 ≤ 32)) batch) <|
  .seq (install h n m K (bits m Y)) live

def work (n m r K Y : ℕ) (W ε : ℝ) :=
  1+(batchCost n m r W ε+(installCost n m K+tableCost n m r (limit n m K) (bits m Y)))

theorem process_spec (space : Allocation n m r K Y h w v) (he : 0 < ε)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight) (prec : prepareBits W ε + 1 < 2^v)
    (input : OutputsSlice s.mem 0 (batchInput G ε r))
    (tape : Loaded h x s) (signs : ∀ i, BitRow (low s) (tapeBase m+i.val*m) (σ i))
    (ok : fast n m K (sampled G.inUnits K x)) :
    ∃ t, ExecWithin v (process h n m K Y) s t (work n m r K Y W ε) ∧
      Solved G (potentials G (sampled G.inUnits K x).1 Y ε σ) (batchBase m r) t ∧
      ∀ j, batchEnd n m r ≤ j → j < h → t.mem j = s.mem j := by
  have cap := space.large
  have pw := Nat.two_pow_pos w
  have gap := space.gap
  let a := s.set 0 (.inl 0)
  have zero := exec_word (s := s) (dst := 0) (Nat.two_pow_pos v)
  obtain ⟨b,batchRun,writes,⟨p,ptr,_,_,values,_⟩,base,_,prep⟩ := batch_spec (s := low a)
    he ratio rfl input signs space.rows (by omega) (by omega) prec
  rw [base,Sum.inl.injEq] at ptr
  subst p
  obtain ⟨c,call,eq,_⟩ := Registers.invokeWithin (x := a) (by decide : 24 ≤ 32) batchRun
  subst b
  have frame (j) (hj : batchEnd n m r ≤ j) : c.mem j = s.mem j :=
    (WritesIn.frame writes batchRun).mem j (by simp [hj])
  have loaded : Loaded h x c := fun i =>
    (frame _ (by unfold poolStart; omega)).trans (tape i)
  have scaled : OutputsSlice c.mem 0 (scaledInput G) :=
    (splitCells (l := scaledInput G) (t := vectorEnc.encode (List.ofFn (coefficients G ε))) prep).1
  obtain ⟨d,F,q,generate,rep,pos,factor,room,lo,rest⟩ := install_spec space
    (scaled_cells (s := c) scaled) base loaded ok
  have sys : OutputsSlice d.mem 0 (scaledInput G) := by
    apply Record.keepSlice scaled
    intro j _ hj
    rw [scaledInput,unit_length] at hj
    exact rest j (.inl (by unfold batchEnd batchBase tapeBase at gap; omega))
  have rhs : Dense.Stored (low d) (batchBase m r) (batchResult G ε σ) := by
    rw [← Dense.table_slice]
    apply Record.keepSlice values
    intro j _ hj
    rw [Dense.table_length] at hj
    change j < batchBase m r + (3+r*n) at hj
    exact rest j (.inl (by unfold batchEnd at gap; omega))
  obtain ⟨t,run,output,keep⟩ := solve_spec rep pos sys factor rhs
    (by unfold batchBase tapeBase; omega) room
  refine ⟨_,zero.within.seq (call.seq (generate.seq (run.mono (tableCost_mono ok.1)))),
    output,fun j low high => ?_⟩
  exact (keep j (.inr low) (.inl (by unfold endFactor; omega))).trans
    ((rest j (.inl high)).trans (frame j low))

def processScores (h n m K Y : ℕ) : BatchCode := .seq (process h n m K Y) collectScores

def scoreWork (n m r K Y : ℕ) (W ε : ℝ) := work n m r K Y W ε + (m*(12*r+21)+23)

theorem processScores_spec (space : Allocation n m r K Y h w v) (he : 0 < ε)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight) (prec : prepareBits W ε + 1 < 2^v)
    (input : OutputsSlice s.mem 0 (batchInput G ε r))
    (tape : Loaded h x s) (signs : ∀ i, BitRow (low s) (tapeBase m+i.val*m) (σ i))
    (ok : fast n m K (sampled G.inUnits K x)) (room : batchEnd n m r+1+m < 2^v) :
    ∃ t, ExecWithin v (processScores h n m K Y) s t (scoreWork n m r K Y W ε) ∧
      Scored G (potentials G (sampled G.inUnits K x).1 Y ε σ) (batchEnd n m r) v t ∧
      ∀ j, batchEnd n m r+(m+1) ≤ j → j < h → t.mem j = s.mem j := by
  obtain ⟨a,run,solve,frame⟩ := process_spec space he ratio prec input tape signs ok
  obtain ⟨t,read,out,keep⟩ := collectScores_spec solve (by have := space.large; have := Nat.two_pow_pos w; omega)
    space.rows (by unfold batchBase tapeBase; omega) room
  exact ⟨_,run.seq read,out,fun j low high =>
    (keep j (.inr low)).trans (frame j (by omega) high)⟩

end GraphAlgorithms.Graph.Resistance
