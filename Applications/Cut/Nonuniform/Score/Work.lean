import Applications.Cut.Nonuniform.Score.Input
import Applications.Cut.Nonuniform.Score.Output

/-! A single program for any number of scores and trials, from the standard
initial memory to the final length-prefixed indicator. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense

def answer (a : Input) := List.ofFn (indicator (result a.C a.D a.F 0))
def selectOutput : Block := .seq batch output
def program : Block := .seq setup selectOutput

def size (n m : ℕ) := n + m*(n^3+1)
def budget (n m : ℕ) := 10+(batchCost n m + outputCost n)
theorem time (n m : ℕ) : budget n m+1 = 21+12*n+m*(17+21*n+18*n^3) := by
  unfold budget batchCost rowCost outputCost
  ring

theorem bound (n m : ℕ) : budget n m+1 ≤ 56*(size n m+1) := by
  have h := Nat.mul_le_mul_left m (Nat.le_self_pow (by decide : 3 ≠ 0) n)
  rw [time,size]
  nlinarith

theorem pc : program.size < 2^8 := by decide

def initial (a : Input) : State :=
  (Cslib.GenericRAM.State.initList (M := Q) (.inl 0) (input.encode a)).data

def start : Rep Q 28 Input := fun w a s =>
  Cslib.WordRAM.logWidth 8 (size a.n a.m) ≤ w ∧ s = initial a

theorem space {n m w : ℕ} (width : Cslib.WordRAM.logWidth 8 (size n m) ≤ w) :
    scores n + m*n < 2^w ∧ m < 2^w ∧ n < 2^w := by
  let k := size n m
  have mn : m*n ≤ k := by
    have h := Nat.mul_le_mul_left m (Nat.le_self_pow (by decide : 3 ≠ 0) n)
    dsimp [k,size]
    nlinarith
  have m₀ : m ≤ k := (Nat.le_mul_of_pos_right _ (Nat.succ_pos (n^3))).trans (Nat.le_add_left ..)
  have n₀ : n ≤ k := Nat.le_add_right ..
  have nn := Nat.mul_le_mul n₀ n₀
  have small : k < 2^(Nat.log 2 k+1) := Nat.lt_pow_succ_log_self (by decide) k
  have square := Nat.mul_le_mul small small
  have big : 2^((Nat.log 2 k+1)*2+6) ≤ 2^w :=
    Nat.pow_le_pow_right (by decide) (by
      change 8*(Nat.log 2 k+1) ≤ w at width
      omega)
  rw [pow_add,pow_mul,sq] at big
  unfold scores second
  change (k+1)*(k+1) ≤ _ at square
  rw [Nat.succ_mul,Nat.mul_succ] at square
  omega

theorem selectOutput_spec {n m w p q r : ℕ} {C D : Fin n → Fin n → ℚ}
    {F : Matrix (Fin m) (Fin n) ℚ} {s : State} (h : Trials s w p q r C D F)
    (idx : s.regs 21 = .inl m) (cols : n < 2^w) :
    ∃ d, ExecWithin w selectOutput s d (batchCost n m + outputCost n) ∧
      slice 26 Rational.vector w (List.ofFn (indicator (result C D F 0))) d := by
  obtain ⟨v,loop,win⟩ := batch_spec h idx
  have keep := Frame.scratch loop {3,4,10,11,12,13,14,15,16,17,18,19,21,23,24,25,26} (by decide)
  obtain ⟨d,run,out⟩ := output_spec win ((keep.reg 0 (by decide)).trans h.control)
    ((keep.reg 1 (by decide)).trans h.one) ((keep.reg 2 (by decide)).trans h.size)
    ((keep.reg 8 (by decide)).trans h.zero) cols
  exact ⟨d,loop.seq run,out⟩

theorem realizes :
    Realizes program start (slice 26 Rational.vector) answer
      (fun a => budget a.n a.m) (fun _ _ => True) := by
  rintro w a s ⟨width,rfl⟩
  obtain ⟨fit,rows,cols⟩ := space width
  obtain ⟨u,init,h,idx⟩ := setup_spec (s := initial a) a rfl
    (Cslib.GenericRAM.State.outputsSlice_initList (M := Q) (r := 28) (.inl 0) _ rfl) fit rows cols
  obtain ⟨d,run,out⟩ := selectOutput_spec h idx cols
  exact ⟨d,init.within.seq run,out,trivial⟩

theorem work : UniformComputableInOLogWord input Rational.vector answer
    (fun a => size a.n a.m) (· + 1) :=
  realizes.work (by decide) pc (by decide : 0 < 56) (fun _ _ hw _ => ⟨hw,rfl⟩)
    (fun a => bound a.n a.m)

theorem execute (a : Input) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 8 (size a.n a.m) ≤ w) :
    ∃ k, ExecutesSlice w (program.program 26) (.initList (.inl 0) (input.encode a))
      (Rational.vector.encode (answer a)) k ∧ k ≤ budget a.n a.m+1 :=
  realizes.executesSlice (a := a) (s := initial a) ⟨hw,rfl⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide) (MatrixAlgorithms.space_of_width hw).1))

end SC.Scores
