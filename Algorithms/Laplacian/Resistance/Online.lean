import Algorithms.Laplacian.Resistance.Draw

/-! Run the signed Laplacian solves and optional leverage sweep from
fair bits. Both interpretations use the same bounded factor law. A
continuation sees the actual final memory and registers. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim Elim.Accelerated RAMLib RAMLib.Online RAMLib.Online.Flat
variable {n m r w v h K Y pc H T : ℕ} {G : Graph n m} {s : BatchState}
    {ε W : ℝ} {wide : 2^1 < 2^v} {prog : Program 32} {test : Score (Exit 32)}

def online (h n m r K Y : ℕ) : Block 32 :=
  .seq (tickets h n m K) <| .seq (signs m r) (.cpu (process h n m K Y))

def onlineScores (h n m r K Y : ℕ) : Block 32 :=
  .seq (online h n m r K Y) (.cpu collectScores)

def onlineCost (n m r K Y : ℕ) (W ε : ℝ) :=
  ticketCost n m K + (drawCost (r*m) 1 + work n m r K Y W ε)

def onlineScoresCost (n m r K Y : ℕ) (W ε : ℝ) :=
  onlineCost n m r K Y W ε + (m*(12*r+21)+23)

theorem online_spec (space : Allocation n m r K Y h w v) (he : 0 < ε)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight) (prec : prepareBits W ε + 1 < 2^v)
    (place : Placed (Source.coin v wide) prog pc (online h n m r K Y))
    (input : Cslib.GenericRAM.OutputsSlice s.mem 0 (batchInput G ε r))
    (timed : test.deadline = true)
    (f : Store (n+1) → (Fin r → Fin m → Bool) → ℝ)
    (done : ∀ z σ t, Solved G (potentials G z Y ε σ) (batchBase m r) t →
      Bound (step (Source.coin v wide) prog) test (pc+(online h n m r K Y).size,t) H T (f z σ)) :
    Bound (step (Source.coin v wide) prog) test (pc,s) H (onlineCost n m r K Y W ε+T)
      (bounded G.inUnits K (fun z => Random.mean (f z))) := by
  rw [onlineCost, Nat.add_assoc, Nat.add_assoc]
  apply tickets_spec space place.left input timed
  intro x a graph tape ok
  apply signs_spec space place.right.left graph tape timed
  intro σ b data loaded rows
  obtain ⟨t,run,out,_⟩ := process_spec space he ratio prec data loaded rows ok
  refine Bound.deadline (Bound.cpu place.right.right run ?_) timed
  simpa only [online,Block.size,Nat.add_assoc] using done _ σ t out

theorem onlineScores_spec (space : Allocation n m r K Y h w v) (he : 0 < ε)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight) (prec : prepareBits W ε + 1 < 2^v)
    (room : batchEnd n m r+1+m < 2^v)
    (place : Placed (Source.coin v wide) prog pc (onlineScores h n m r K Y))
    (input : Cslib.GenericRAM.OutputsSlice s.mem 0 (batchInput G ε r))
    (timed : test.deadline = true)
    (f : Store (n+1) → (Fin r → Fin m → Bool) → ℝ)
    (done : ∀ z σ t, Scored G (potentials G z Y ε σ) (batchEnd n m r) v t →
      Bound (step (Source.coin v wide) prog) test (pc+(onlineScores h n m r K Y).size,t) H T
        (f z σ)) :
    Bound (step (Source.coin v wide) prog) test (pc,s) H (onlineScoresCost n m r K Y W ε+T)
      (bounded G.inUnits K (fun z => Random.mean (f z))) := by
  rw [onlineScoresCost,Nat.add_assoc]
  apply online_spec space he ratio prec place.left input timed f
  intro z σ a h
  have cap := space.large
  have pos := Nat.two_pow_pos w
  obtain ⟨t,run,out,_⟩ := collectScores_spec h (by omega) space.rows
    (by unfold batchBase tapeBase; omega) room
  refine Bound.deadline (Bound.cpu place.right run ?_) timed
  simpa only [onlineScores,Block.size,Nat.add_assoc] using done z σ t out

end GraphAlgorithms.Graph.Resistance
