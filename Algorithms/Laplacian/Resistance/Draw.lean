import Algorithms.Laplacian.Resistance.Process
import Algorithms.Matrix.RowMajor.Signs

/-! Two independent batches of fair bits. The first fills the compact
factor ticket pool. The second writes signs in row-major order. A deadline
test may charge a failed factor work limit before drawing any signs. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim Elim.Accelerated Elim.Incidence
open RAMLib RAMLib.Algebraic RAMLib.Online RAMLib.Online.Flat
variable {n m r w v h K Y pc H T : ℕ} {G : Graph n m} {s : BatchState}
    {x : Tape n m K} {ε : ℝ} {wide : 2^1 < 2^v}
    {prog : Program 32} {test : Score (Exit 32)}

def slots := Registers.initial (by decide : 9 ≤ 32)

def tickets (h n m K : ℕ) : Block 32 :=
  WordTable.generate slots (poolStart h n m K) (Discrete.count n m (logCopies n K) K)
    (Discrete.bits n m (logCopies n K) K)

def signs (m r : ℕ) : Block 32 := WordTable.generate slots (tapeBase m) (r*m) 1

def drawCost (n b : ℕ) := (16*b+10)*n+7

def ticketCost (n m K : ℕ) :=
  drawCost (Discrete.count n m (logCopies n K) K) (Discrete.bits n m (logCopies n K) K)

def bitCount (n m r K : ℕ) := Machine.Stream.queries n m (logCopies n K) K + r*m

theorem drawCost_eq (wide : 2^1 < 2^v) (n b : ℕ) :
    5+WordTable.time (Source.coin v wide) n b = drawCost n b := by
  change 5+((3+((9+4+3)*b+2)+3+2)*n+2) = (16*b+10)*n+7
  ring

private def decode (n m K : ℕ) : Tape n m K ≃
    Words.Buffer (Discrete.count n m (logCopies n K) K) (Discrete.bits n m (logCopies n K) K) :=
  Equiv.arrowCongr (Equiv.refl _) (Random.binary _)

theorem Allocation.ticketSpace (space : Allocation n m r K Y h w v) :
    poolStart h n m K + Discrete.count n m (logCopies n K) K < 2^v ∧
    2^Discrete.bits n m (logCopies n K) K < 2^v := by
  have slotsFit := pool_fit space.factor
  have big := space.large
  have fit := (Machine.Stream.width_limits space.factor).2.2.1
  exact ⟨by unfold poolStart; omega,fit.trans (by omega)⟩

theorem Allocation.signSpace (space : Allocation n m r K Y h w v) :
    tapeBase m + r*m < 2^v ∧ 2^1 < 2^v := by
  have gap := space.gap
  have cap := space.large
  have pos := Nat.two_pow_pos w
  unfold batchEnd batchBase at gap
  omega

theorem tickets_spec (space : Allocation n m r K Y h w v)
    (place : Placed (Source.coin v wide) prog pc (tickets h n m K))
    (input : Cslib.GenericRAM.OutputsSlice s.mem 0 (preparedEnc.encode (prepared G ε)))
    (timed : test.deadline = true)
    (f : Store (n+1) → ℝ)
    (done : ∀ x t, Cslib.GenericRAM.OutputsSlice t.mem 0 (preparedEnc.encode (prepared G ε)) → Loaded h x t →
      fast n m K (sampled G.inUnits K x) →
      Bound (step (Source.coin v wide) prog) test (pc+(tickets h n m K).size,t) H T
        (f (sampled G.inUnits K x).1)) :
    Bound (step (Source.coin v wide) prog) test (pc,s) H (ticketCost n m K+T)
      (bounded G.inUnits K f) := by
  classical
  let e := decode n m K
  let g := fun a =>
    if fast n m K (sampled G.inUnits K (e.symm a)) then
      f (sampled G.inUnits K (e.symm a)).1 else 1
  have eq : bounded G.inUnits K f = Random.mean g :=
    Random.mean_equiv e (by intro i; simp only [g,Equiv.symm_apply_apply])
  obtain ⟨room,fit⟩ := space.ticketSpace
  have gap := space.gap
  have sep : (preparedEnc.encode (prepared G ε)).length ≤ poolStart h n m K := by
    rw [prepared_length]
    unfold batchEnd batchBase tapeBase at gap
    unfold poolStart
    omega
  rw [eq,ticketCost,← drawCost_eq wide]
  refine Bound.deadline (WordTable.generate_spec place room fit g ?_) timed
  intro a t written
  dsimp only [g]
  split
  · rename_i ok
    refine done (e.symm a) t (Record.keepSlice input
      (fun j _ hj => written.frame j (.inl (by omega)))) ?_ ok
    intro i
    have same : Random.binary _ (e.symm a i) = a i := congrFun (e.apply_symm_apply a) i
    rw [same]
    exact written.cells i
  exact Bound.late timed

theorem signs_spec (space : Allocation n m r K Y h w v)
    (place : Placed (Source.coin v wide) prog pc (signs m r))
    (input : Cslib.GenericRAM.OutputsSlice s.mem 0 (preparedEnc.encode (prepared G ε)))
    (tape : Loaded h x s) (timed : test.deadline = true)
    (f : (Fin r → Fin m → Bool) → ℝ)
    (done : ∀ σ t, Cslib.GenericRAM.OutputsSlice t.mem 0 (preparedEnc.encode (prepared G ε)) → Loaded h x t →
      (∀ i, BitRow (low t) (tapeBase m+i.val*m) (σ i)) →
      Bound (step (Source.coin v wide) prog) test (pc+(signs m r).size,t) H T (f σ)) :
    Bound (step (Source.coin v wide) prog) test (pc,s) H (drawCost (r*m) 1+T)
      (Random.mean f) := by
  have gap := space.gap
  unfold batchEnd batchBase at gap
  have sep : (preparedEnc.encode (prepared G ε)).length ≤ tapeBase m := by rw [prepared_length,tapeBase]
  rw [← Random.mean_equiv (signLayout r m) (f := fun t => f (signLayout r m t))
    (fun _ => rfl), ← drawCost_eq wide]
  refine Bound.deadline (WordTable.generate_spec place space.signSpace.1 wide _ ?_) timed
  intro a t written
  refine done (signLayout r m a) t (Record.keepSlice input
    (fun j _ hj => written.frame j (.inl (by omega))))
    (fun i => (written.frame _ (.inr (by unfold poolStart; omega))).trans (tape i)) ?_
  intro i j
  let l := finProdFinEquiv (i,j)
  have eq : tapeBase m+i.val*m+j.val = tapeBase m+l.val := by
    change _ = tapeBase m+(j.val+m*i.val)
    ring
  rw [eq]
  refine (written.cells l).trans ?_
  change Sum.inl (β := ℝ) (a l).val = .inl (finTwoEquiv (a l)).toNat
  generalize a l = u
  fin_cases u <;> rfl

end GraphAlgorithms.Graph.Resistance
