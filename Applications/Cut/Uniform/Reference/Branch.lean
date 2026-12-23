import Applications.Cut.Uniform.Reference.Evaluate
import Applications.Cut.Uniform.Reference.Sweep
import Applications.Cut.Uniform.Reference.PowerBudget

/-! The cleared loop limit selects the sweep. Exhausting the iteration
count without a hit selects the sketch and the weight update. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms SparseTests RAMLib RAMLib.Algebraic RAMLib.Registers
open RAMLib.Online RAMLib.Online.Flat
variable {n m k q w p pc H T : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b} {u : Turn n m}
    {prog : Program 25} {score : Score (Exit 25)} {wide : 2^1 < 2^w}

def branch (n m k p : ℕ) : CPU 25 :=
  .seq (.op (.const 1 (.word 0))) (.branch (belowLength 1 24)
    (.seq (fast n m k p) (.op (.const 24 (.word 1))))
    (.seq (sweep n m k p) (.op (.const 24 (.word 0)))))

def branchTime (n m k : ℕ) :=
  4+max (fastTime n m (k*n) (m*(1+2*k))) (GraphAlgorithms.Sweep.residentTime n m)

def Consumed (s : Data 25) (σ : Active b) (u : Turn n m) :=
  ∃ d : ℕ, s.regs 24 = .inl d ∧ σ.val.labels.length = (b.after σ u).labels.length + d

theorem Powered.branch (h : Powered p w y b σ u) (param : (parameter k : ℝ) = b.K) :
    ∃ t, Cslib.GenericRAM.ExecWithin w (Board.branch n m k p) y.2 t (branchTime n m k) ∧
      Position p w t b (b.after σ u) ∧ t.regs 8 = y.1 ∧ Consumed t σ u := by
  let s := y.2.set 1 (.inl 0)
  have same : Powered p w (s.regs 8,s) b σ u := by
    refine ⟨h.toSampled.keep (fun _ _ => rfl) ?_,h.ok,h.ones,?_⟩
    · rintro _ (rfl|rfl|rfl|rfl|rfl) <;> rfl
    exact h.answer
  have init := exec_word (s := y.2) (dst := 1) (Nat.two_pow_pos w)
  by_cases hit : y.2.regs 24 = .inl 0
  · have guard := wordLt_eval (s := s) (idx := 1) (len := 24) (Nat.two_pow_pos w) (Nat.two_pow_pos w) rfl hit
    obtain ⟨t,⟨j,hj,go⟩,out,ret⟩ := same.sweep hit
    refine ⟨t.set 24 (.inl 0),⟨1+(j+1+2),by clear * - hj; unfold branchTime; omega,
      init.seq (.branch_neg (by simpa using guard) (go.seq (exec_word (Nat.two_pow_pos w))))⟩,
      out.keep rfl rfl (fun _ _ => rfl),ret.trans h.ret.symm,0,rfl,?_⟩
    rw [(h.choice hit).2.1,Nat.add_zero]
  have limit : s.regs 24 = .inl (6*Work.precision n Work.onlineExponent 5) := by
    rcases h.answer with ⟨lim,_⟩|⟨lim,_⟩
    · exact lim
    exact (hit lim).elim
  have fit : 6*Work.precision n Work.onlineExponent 5 < 2^w := by
    have lo := Nat.lt_two_pow_self (n := ticketWidth n)
    have room := solver_room h.fit
    unfold Work.precision Work.onlineExponent
    unfold ticketWidth at lo room
    omega
  have pos := (Work.bits_pos n).trans_le (Work.precision_ge n Work.onlineExponent 5)
  have guard := wordLt_eval (s := s) (idx := 1) (len := 24) (Nat.two_pow_pos w) fit rfl limit
  obtain ⟨t,⟨j,hj,go⟩,out,ret,tail⟩ := same.fast param hit
  have one : 1 < 2^w := by clear * - fit pos; omega
  have dec : σ.val.labels.length = (b.after σ u).labels.length + 1 := by
    rw [tail,List.length_tail]
    have posLabels := List.length_pos_iff.mpr σ.property
    clear * - posLabels
    omega
  refine ⟨t.set 24 (.inl 1),⟨1+(j+1+1),?_,init.seq (.branch_pos (by simpa [pos] using guard)
    (go.seq (exec_word one)))⟩,out.keep rfl rfl (fun _ _ => rfl),ret.trans h.ret.symm,1,rfl,dec⟩
  have small := count_le b h.held.tests h.held.levels
  have count : b.coordinates.length ≤ m*(1+2*k) := Owners.pairs_bound _
  clear * - hj small count
  unfold branchTime fastTime Pricing.updateTime at *
  omega

def turn (n m k p : ℕ) := (firstWalk n m k p).seq (.cpu (branch n m k p))
def turnTime (src : Online.Source) (n m k : ℕ) := firstWalkTime src n m + branchTime n m k

def Advanced (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b) :=
  ∃ a : Turn n m, b.viable σ a ∧ Position p w y.2 b (b.after σ a) ∧
    y.1 = y.2.regs 8 ∧ Consumed y.2 σ a

def Completed (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) :=
  ∃ ne, Advanced p w y b (b.opening ne)

theorem Pending.turn (h : Pending p w y b σ) (param : (parameter k : ℝ) = b.K)
    (place : Placed (Source.coin w wide) prog pc (Board.turn n m k p))
    (timed : score.deadline = true) {δ : ℝ} (nn : 0 ≤ δ)
    (done : ∀ z, Advanced p w z b σ → z.1 = y.1 →
      Bound (Flat.step (Source.coin w wide) prog) score
        (pc+(Board.turn n m k p).size,z.2) H T δ) :
    Bound (Flat.step (Source.coin w wide) prog) score (pc,y.2) H
      (turnTime (Source.coin w wide) n m k+T) (turnRisk n+δ) := by
  rw [turnTime,Nat.add_assoc]
  apply h.first_walk place.left timed nn
  rintro z ⟨a,walked⟩ key
  obtain ⟨t,run,next,ret,dec⟩ := walked.branch param
  have free : score.pay (branchTime n m k) 0 = 0 := by
    simp [Score.pay,(score.limited timed).1,(score.limited timed).2.1]
  rw [← zero_add δ,← free]
  apply Bound.cpu place.right run
  simpa only [Board.turn,Flat.Block.size,Nat.add_assoc] using!
    done (t.regs 8,t) ⟨a,walked.ok,next,rfl,dec⟩ (ret.trans key)

end UniformCut.RAM.Numerical.Board
