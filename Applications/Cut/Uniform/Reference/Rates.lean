import Applications.Cut.Uniform.Reference.Active
import Applications.Cut.Uniform.Reference.RateBudget

/-! From the online setup exit to the final occupation vector. Each
shifted request is determined by its actual predecessor. A successful
continuation sees the current board and the final rate tape. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim RAMLib RAMLib.Online RAMLib.Online.Flat
variable {n m k q w p pc H T : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)}
    {prog : Program 25} {score : Score (Exit 25)} {wide : 2^1 < 2^w}
local notation "gameBits" => Work.precision n Work.onlineExponent 5
local notation "A" => rateBase n m k p
local notation "B" => Assembly.buffer n m (A)

def rates (n m k p : ℕ) :=
  let a := rateBase n m k p
  RateLoop.iterations (Assembly.buffer n m a) (a+m) (a+m+m) n m (tickets n) (precision n)

abbrev RateTape (n m : ℕ) := RateLoop.Tape n m (tickets n)

variable (b : Board n m (Fin q) (Fin k)) (σ : Active b)

def alpha := PricedState.degree b.G b.is b.ls b.owner b.t (σ.val)

def rateLaw := RateLoop.distribution (b.rateSystem (σ.val)) b.edges
  (b.alpha σ) 13 (ticketWidth n) .binary (gameBits) (tickets n)

def sound (t : RateTape n m) :=
  RateLoop.Sound (b.rateSystem (σ.val)) (b.alpha σ) (gameBits) 13 (ticketWidth n) t

def occupation (t : RateTape n m) :=
  RateLoop.occupation (b.rateSystem (σ.val)) (b.alpha σ) (gameBits) 13 (ticketWidth n) t
    (RateLoop.rounds n)

theorem rate_risk : (b.rateLaw σ).mean (fun t => SC.miss (b.sound σ t)) ≤
    (RateLoop.rounds n + 1 : ℝ) * (4/(tickets n : ℝ)) := by
  have hw := stream_width b.hn (show m ≤ n^2 by simpa using b.cert.length_bound)
  obtain ⟨nn,risk⟩ := PricedState.turn b.G b.edges b.is b.test b.ls b.owner b.t
    (σ.val) b.hn b.conn b.cert b.layout .binary 13 (ticketWidth n)
    (Work.precision_ge n Work.onlineExponent 5) (Adaptive.confidence_pos b.hn Work.onlineExponent 5)
    (Incidence.Machine.Stream.width_limits hw).1
  let G := b.rateSystem (σ.val)
  let law (t : RateTape n m) := Incidence.Sampler.binary.law
    (RateLoop.walkGraph G (b.alpha σ) (gameBits) 13 (ticketWidth n) t) 1 (fun _ => one_pos) (tickets n)
  have lower := (b.rateLaw σ).first_miss_le law (P := b.sound σ)
    (Q := PricedState.Valid b.G b.edges b.is b.test b.ls b.owner b.t
      (σ.val) nn (gameBits) 13 (ticketWidth n) (k := tickets n)) (fun _ ok => ok.1)
  exact lower.trans risk

variable {b σ}
theorem Pending.rates (h : Pending p w y b σ)
    (place : Placed (Source.coin w wide) prog pc (Board.rates n m k p))
    (timed : score.deadline = true) (f : RateTape n m → ℝ)
    (miss : ∀ t, ¬ b.sound σ t → 1 ≤ f t)
    (done : ∀ t z, b.sound σ t →
      RateLoop.Finished (B) (ticketWidth n) y.2 z (b.occupation σ t) →
      Bound (Flat.step (Source.coin w wide) prog) score
        (pc+(Board.rates n m k p).size,z) H T (f t)) :
    Bound (Flat.step (Source.coin w wide) prog) score (pc,y.2) H
      (rateTime (Source.coin w wide) n m+T) ((b.rateLaw σ).mean f) := by
  have low : COO.columns m+m ≤ A := by
    have pow := Nat.two_pow_pos (SparseTests.Pricing.privateBits n m k)
    unfold rateBase SparseTests.Pricing.upper SparseTests.Pricing.arena COO.width COO.height COO.weights
    omega
  have base : RateLoop.Base (b.rateSystem (σ.val)) (b.alpha σ)
      ((A)+m) ((A)+m+m) (B) y.2 :=
    ⟨⟨h.held.packed.table.row,h.held.packed.table.col,h.arrays.weights,h.arrays.degree⟩,
      by unfold Assembly.buffer; omega,by unfold Assembly.buffer; omega,le_rfl⟩
  have hw := stream_width b.hn (show m ≤ n^2 by simpa using b.cert.length_bound)
  exact RateLoop.iterations_spec (G := b.rateSystem (σ.val)) (α := b.alpha σ)
    (s := y.2) (p := (gameBits)) (j := 13) (k := tickets n) (w := ticketWidth n)
    b.edges place base h.input (by have := b.hn; omega) hw (max_lt_iff.mp (max_lt_iff.mp h.held.fit).2).1.le
    timed f miss done

end UniformCut.RAM.Numerical.Board
