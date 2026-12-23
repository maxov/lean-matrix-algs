import Applications.Cut.Uniform.Reference.TurnBudget
import Applications.Cut.Uniform.Solver.Walk.Loop

/-! Run the centered iteration on the same physical board as the rate
solves. The stopping comparison is the numerical controller's test. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Electrical.Power
open RAMLib.Algebraic RAMLib RAMLib.Registers RAMLib.Online.Flat CutCertificate
variable {n m k q w p : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b} {u : Turn n m}
local notation "P" => Work.precision n Work.onlineExponent 5
local notation "Q" => poolAt n m k p
local notation "D" => diagonalAt n m k p
local notation "C" => tickets n
local notation "B" => Assembly.buffer n m (rateBase n m k p)
local notation "g" => Walk.probesAt (Q) n m (C)

theorem pool_safe (n m k p : ℕ) : poolAt n m k p+Walk.size n m (tickets n) ≤ diagonalAt n m k p := by
  unfold diagonalAt Walk.endAt Walk.probesAt
  omega

theorem Sampled.keep (h : Sampled p w y b σ u) {t : Data 25}
    (same : ∀ i, i < D → t.mem i = y.2.mem i)
    (save : ∀ i, RateLoop.persistent i → t.regs i = y.2.regs i) :
    Sampled p w (t.regs 8,t) b σ u := by
  have room := pool_safe n m k p
  unfold poolAt walkAt at room
  have fr : Assembly.Preserved (view (localReg 1) y.2) (view (localReg 1) t) (B) :=
    ⟨save 3 (.inl rfl),save 8 (by simp [RateLoop.persistent]),save 17 (by simp [RateLoop.persistent]),
      save 18 (by simp [RateLoop.persistent]),save 19 (by simp [RateLoop.persistent]),
      fun j hj => same j (by omega)⟩
  obtain ⟨x,eq,table⟩ := h.shared
  refine ⟨h.toAssembled.keep rfl fr,h.fit,⟨h.fixed.1,?_,?_⟩,⟨x,eq,?_⟩,?_⟩
  · exact fun i => (same ((B)+i.val) (by omega)).trans (h.fixed.2.1 i)
  · exact fun i => (same (walkAt n m k p+i.val) (by unfold walkAt; omega)).trans (h.fixed.2.2 i)
  · intro i
    have hi : i.val < Walk.size n m (C) := i.isLt
    exact (same ((Q)+i.val) (by unfold poolAt walkAt; omega)).trans (table i)
  apply Record.keepSlice h.probes
  intro j _ hj
  rw [Grid.Coordinates.Decoder.length] at hj
  exact same j hj

theorem walk_good (σ : Active b) (a : RateTape n m) (x : Vec n) :
    Good (b.walk σ a) x ↔ passes b (b.walk σ a).weight x := by
  simp only [Good,passes,Spectral.dot,Spectral.form,total_finRange,GraphAlgorithms.Graph.energy_eq,
    sq,dotProduct]
  rfl

def power (n m k p : ℕ) : CPU 25 :=
  let a := poolAt n m k p
  let d := diagonalAt n m k p
  .seq (Walk.start (Walk.probesAt a n m (tickets n)) d n)
    (Walk.powerLoop 1 (COO.columns m) (walkAt n m k p) a d n m (tickets n)
      (Work.precision n Work.onlineExponent 5))

def powerTime (n m : ℕ) := 25*n+32+Walk.loopTime n m (tickets n) (Work.precision n Work.onlineExponent 5)

structure Powered (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b) (u : Turn n m)
    : Prop extends Sampled p w y b σ u where
  ok : b.viable σ u
  ones : Holds (view Walk.regs y.2) (diagonalAt n m k p) (1 : Vec n)
  answer : let W := b.walk σ u.1.1
    Walk.Result (Work.precision n Work.onlineExponent 5) (diagonalAt n m k p)
      (passes b W.weight) (WalkCall.power (resolve W (Work.precision n Work.onlineExponent 5)
        (ticketWidth n) u.1.2) u.2.1) y.2

theorem Sampled.system (h : Sampled p w y b σ u) (ok : b.viable σ u)
    (ones : Holds (view Walk.regs y.2) (D) (1 : Vec n)) :
    let W := b.walk σ u.1.1
    ∃ words : Pool n m (C), Walk.tickets W words = u.1.2 ∧
      Walk.Fixed W words 1 (COO.columns m) (walkAt n m k p) (Q) (D) (P) (ticketWidth n) w y.2 := by
  intro W
  obtain ⟨x,eq,table⟩ := h.shared
  have low : COO.columns m+m ≤ rateBase n m k p := by
    have pow := Nat.two_pow_pos (SparseTests.Pricing.privateBits n m k)
    unfold rateBase SparseTests.Pricing.upper SparseTests.Pricing.arena COO.width COO.height COO.weights
    omega
  have safe := pool_safe n m k p
  have limit : walkAt n m k p+m ≤ D := (Nat.le_add_right _ _).trans safe
  have room := solver_room h.fit
  have hn := b.hn
  refine ⟨x,eq,by omega,stream_width hn (by simpa using b.cert.length_bound),room.le,?_,?_,?_,
    limit,safe,h.held.packed.table.row,h.held.packed.table.col,h.fixed.2.2,ones,table⟩
  · rw [eq]
    exact ok.2.2.1
  · unfold walkAt Assembly.buffer at limit
    unfold COO.columns at low
    omega
  unfold walkAt Assembly.buffer at limit
  omega

theorem Sampled.power (h : Sampled p w y b σ u) (ok : b.viable σ u) :
    ∃ z : Exit 25, Cslib.GenericRAM.ExecWithin w (Board.power n m k p) y.2 z.2 (powerTime n m) ∧
      z.1 = y.1 ∧ Powered p w z b σ u := by
  have room := solver_room h.fit
  unfold walkSolver at room
  have pos := Nat.two_pow_pos (ticketWidth n)
  have safe : (g)+n ≤ D := by unfold diagonalAt Walk.endAt Grid.Coordinates.count; omega
  obtain ⟨t,init,one,vec,fr,save⟩ := Walk.start_spec (by omega : 1 < 2^w)
    (by omega : (D)+n+n < 2^w) safe (Walk.gaussian (s := y.2) h.probes)
  have sample := h.keep (t := t) (fun j hj => fr j (.inl hj)) (fun j hj => save j (.inl hj))
  obtain ⟨x,eq,sys⟩ := sample.system ok one
  have fit : 6*(P) < 2^w := by
    have lo := Nat.lt_two_pow_self (n := ticketWidth n)
    unfold Work.precision Work.onlineExponent
    unfold ticketWidth at room lo pos
    omega
  obtain ⟨z,go,answer,mem,regs⟩ := Walk.powerLoop_spec sys fit vec (by
    rw [eq]
    intro v i past
    apply ok.2.2.2.1.2 i
    intro j hj hit
    exact past j hj ((walk_good _ _ _).mpr hit))
  rw [eq] at answer
  have result := sample.keep (t := z) (fun j hj => mem j (.inl (by omega))) regs
  refine ⟨(z.regs 8,z),init.seq go,(regs 8 (by simp [RateLoop.persistent])).trans
    ((save 8 (by simp [Walk.kept,RateLoop.persistent])).trans h.ret.symm),result,ok,?_,?_⟩
  · exact fun i => (mem ((D)+i.val) (.inl (by omega))).trans (one i)
  simpa only [Walk.Result,walk_good] using! answer

end UniformCut.RAM.Numerical.Board
