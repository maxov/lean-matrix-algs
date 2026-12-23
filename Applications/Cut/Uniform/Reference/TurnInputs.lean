import Applications.Cut.Uniform.Reference.WalkWeights

/-! Joint physical input to the first walk. The rate tape, one reusable
solver table and a fresh probe batch have the law of the numerical game. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open GraphAlgorithms GraphAlgorithms.Elim RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat
variable {n m k q w p pc H T : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b}
    {prog : Program 25} {score : Score (Exit 25)} {wide : 2^1 < 2^w}
local notation "P" => Work.precision n Work.onlineExponent 5
local notation "Q" => poolAt n m k p
local notation "B" => Assembly.buffer n m (rateBase n m k p)

abbrev Turn (n m : ℕ) := Numerical.Input n m (tickets n)

structure Sampled (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b) (u : Turn n m)
    : Prop extends Assembled p w y b σ where
  fit : reserve n m k p < 2^w
  fixed : Materialized p y b σ u.1.1
  shared : ∃ x : Pool n m (tickets n), Walk.tickets (b.walk σ u.1.1) x = u.1.2 ∧
    ∀ i, y.2.mem (poolAt n m k p+i.val) = .inl (x i).val
  probes : Cslib.GenericRAM.OutputsSlice y.2.mem (Walk.probesAt (poolAt n m k p) n m (tickets n))
    (Grid.Coordinates.Decoder.output (Work.precision n Work.onlineExponent 5) u.2)

def generate (n m k p : ℕ) :=
  (startWalk n m k p).seq
    (Walk.fresh (poolAt n m k p) n m (tickets n) (Work.precision n Work.onlineExponent 5))

def generateTime (src : Online.Source) (n m : ℕ) :=
  startWalkTime src n m + Walk.freshTime src n m (tickets n) (Work.precision n Work.onlineExponent 5)

theorem Assembled.sampled (h : Assembled p w y b σ) (fit : reserve n m k p < 2^w)
    {t : RateTape n m} {x : Pool n m (tickets n)} {z : Observed.Draw (Fin n)} {s : Data 25}
    (mat : Materialized p y b σ t) (draw : Walk.Batch (Q) (P) y.2 s x z) :
    Sampled p w (s.regs 8,s) b σ ((t,Walk.tickets (b.walk σ t) x),z) := by
  have keep (j) (hj : j < walkAt n m k p+m) : s.mem j = y.2.mem j := draw.frame j (.inl hj)
  have fr : Assembly.Preserved (view (localReg 1) y.2) (view (localReg 1) s) (B) :=
    ⟨draw.regs 3 (.inl rfl),draw.regs 8 (.inr (.inl rfl)),draw.regs 17 (by simp [RateLoop.persistent]),
      draw.regs 18 (by simp [RateLoop.persistent]),draw.regs 19 (by simp [RateLoop.persistent]),
      fun j hj => keep j (by unfold walkAt; omega)⟩
  refine ⟨h.keep rfl fr,fit,⟨mat.1,?_,?_⟩,⟨x,rfl,draw.table⟩,draw.probes⟩
  · exact fun i => (keep ((B)+i.val) (by unfold walkAt; omega)).trans (mat.2.1 i)
  exact fun e => (keep (walkAt n m k p+e.val) (by omega)).trans (mat.2.2 e)

theorem Pending.generate_spec (h : Pending p w y b σ)
    (nn : Numerical.Ready b (Labels b))
    (place : Placed (Source.coin w wide) prog pc (generate n m k p))
    (timed : score.deadline = true) (f : Turn n m → ℝ)
    (miss : ∀ a, ¬ b.sound σ a.1.1 → 1 ≤ f a)
    (done : ∀ a z, Sampled p w z b σ a → z.1 = y.1 →
      Bound (Flat.step (Source.coin w wide) prog) score
        (pc+(generate n m k p).size,z.2) H T (f a)) :
    Bound (Flat.step (Source.coin w wide) prog) score (pc,y.2) H
      (generateTime (Source.coin w wide) n m+T)
      ((Numerical.draw b nn .binary (P) (ticketWidth n) (tickets n) (σ.val)).mean f) := by
  have density : m ≤ n^2 := by simpa using b.cert.length_bound
  have hw := stream_width b.hn density
  have word := (Incidence.Machine.Stream.width_limits hw).2.2.1
  obtain ⟨count,bits,_⟩ := probe_budget m b.hn
  rw [Cslib.WordRAM.Fits,zero_add] at count
  have fm : m < 2^ticketWidth n := by
    refine density.trans_lt ((Nat.pow_lt_pow_left (Work.width n) (by decide : 2 ≠ 0)).trans_le ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold ticketWidth; omega)
  have space : Walk.probesAt (Q) n m (tickets n)+2^ticketWidth n ≤ 2^w := by
    have fit := solver_room h.held.fit
    unfold walkSolver diagonalAt Walk.endAt at fit
    omega
  let L (t : RateTape n m) := Incidence.Sampler.binary.law (b.walk σ t) 1 (fun _ => one_pos) (tickets n)
  let D := Grid.Coordinates.probes n m (P)
  let g (t : RateTape n m) := (L t).mean fun x => D.mean (fun z => f ((t,x),z))
  have bad (t) (ht : ¬ b.sound σ t) : 1 ≤ g t := by
    refine ((L t).const 1).ge.trans ((L t).mono fun x => ?_)
    exact (D.const 1).ge.trans (D.mono fun z => miss ((t,x),z) ht)
  rw [generateTime,startWalkTime,Nat.add_assoc,Nat.add_assoc]
  apply h.rates place.left.left timed g bad
  intro t d ok finished
  have rated := h.rated ok finished
  obtain ⟨u,go,key,ready,mat⟩ := rated.weights_for ok finished.vector
  have rest := Walk.fresh_spec (s := u.2) (score := score) (T := T) (H := H) (b.walk σ t)
    place.right ((Work.bits_pos n).trans_le (Work.precision_ge n Work.onlineExponent 5))
    fm bits count word space timed (fun x z => f ((t,x),z)) (by
      intro x z r batch
      have ret := (batch.regs 8 (.inr (.inl rfl))).trans (ready.ret.symm.trans
        (key.trans ((finished.regs 8 (.inr (.inl rfl))).trans h.ret.symm)))
      simpa only [generate,Flat.Block.size,Nat.add_assoc] using
        done _ (r.regs 8,r) (ready.sampled h.held.fit mat batch) ret)
  have free : score.pay (17*m+10) 0 = 0 := by
    simp [Score.pay,(score.limited timed).1,(score.limited timed).2.1]
  rw [← zero_add (g t),← free]
  apply Bound.cpu place.left.right go
  simpa only [startWalk,Flat.Block.size,Nat.add_assoc] using! rest

end UniformCut.RAM.Numerical.Board
