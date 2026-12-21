import MatrixAlgorithms.PairSums
import MatrixAlgorithms.Scalar

/-!
# From a scalar expression to a complete vector algorithm

The same scalar certificate gives a read-only call on two live arrays, a full
program on an encoded pair, and a logarithmic-word complexity theorem. The code
size determines a sufficient width even for long expressions.
-/
namespace MatrixAlgorithms.Scalar
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel MatrixAlgorithms.Vector
noncomputable section

variable {f : ℝ → ℝ → ℝ} (e : Scalar f)

def call := reduce (.seq (pair 4) e.code)
def program := reducePair e.code
def steps (n : ℕ) := (e.cost+8)*n + 11

/-- Read two arrays from arbitrary bases, including identical bases. Both arrays,
the whole memory and the caller's protected registers survive the call. -/
theorem sum_call {w p q : ℕ} {s : D} {a : PairInput}
    (head : Bounds s a.n) (left : s.regs 4 = .inl p) (right : s.regs 5 = .inl q)
    (fit : a.n < 2^w) (hp : p+a.n ≤ 2^w) (hq : q+a.n ≤ 2^w)
    (hx : Holds s p a.x) (hy : Holds s q a.y) :
    ∃ t, ExecWithin w e.call s t ((e.cost+8)*a.n+4) ∧
      t.regs 11 = .inr (sumPairs f a) ∧ Keep s t ∧ t.mem = s.mem := by
  obtain ⟨t,run,post⟩ := reducePair_spec e.correct head left right fit hp hq hx hy
  refine ⟨t,run.mono ?_,post⟩
  rw [Nat.mul_comm a.n,show 4+e.cost+4 = e.cost+8 by omega]
  omega

theorem sum_time : Realizes e.program (entry pairEnc) (slice 0 encReal) (sumPairs f)
    (fun a => (e.cost+8)*a.n + 10) (Frame Set.univ {0}) :=
  reducePair_time e.correct

theorem sum_run (a : PairInput) {w : ℕ} (wide : 8 ≤ w) (labels : e.program.size < 2^w)
    (fit : InputFits w (pairEnc.encode a)) :
    ∃ t, ExecutesSlice (M := real) w (e.program.program 0)
      (.initList (.inl 0) (pairEnc.encode a)) [.inr (sumPairs f a)] t ∧ t ≤ e.steps a.n :=
  e.sum_time.executesSlice (a := a) ⟨wide,fit,rfl⟩ labels

private def width (p : Block) := max 8 (Nat.log 2 p.size + 1)

private theorem labelsFit (p : Block) : p.size < 2^width p :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))

private theorem start (p : Block) (a : PairInput) (w : ℕ)
    (wide : Cslib.WordRAM.logWidth (width p) a.n ≤ w) (fit : InputFits w (pairEnc.encode a)) :
    entry pairEnc w a (initial (pairEnc.encode a)) :=
  ⟨(le_max_left ..).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans wide),fit,rfl⟩

include e

theorem sum_work : RealComputableInO (sumPairs f) (· + 1) PairInput.n := by
  apply e.sum_time.work (k := width e.program) (c := e.cost+11) (by unfold width; omega)
    (labelsFit e.program) (by omega) (start e.program)
  intro a
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

/-- The same scalar proof gives a pointwise update with the first array reused. -/
theorem zip_work : RealComputableInO (pointwise f) (· + 1) PairInput.n := by
  apply (zip_time e.correct).work (k := width (zipProgram e.code)) (c := e.cost+9) (by unfold width; omega)
    (labelsFit _) (by omega) (start _)
  intro a
  rw [Nat.mul_add (e.cost+9),Nat.mul_comm a.n,Nat.mul_one]
  omega

end
end MatrixAlgorithms.Scalar
