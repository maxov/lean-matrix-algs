import Applications.Cut.Uniform.Reference.Playing
import Applications.Cut.Uniform.Rounding.Counters

/-! Initialize the game counter from the resident test count. The
word bound follows from the same schedule cap as the probability bound. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms SparseTests RAMLib RAMLib.Registers RAMLib.Online.Flat RAMLib.Algebraic
open Cslib.GenericRAM.Algebraic RealCut Observed Work
variable {n m k q w p : ℕ} {b : Board n m (Fin q) (Fin k)} {y : Exit 25}

def countReg := Registers.initial (show 6 ≤ 25 by decide)

def setCount (m k : ℕ) : CPU 25 :=
  .seq (.op (.const 0 (.word m))) <|
  .seq (.op (.alu .wordAdd 0 ![0,17])) <|
  .seq (.op (.alu .toField 0 ![0])) <|
  .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 5 (.rational (parameter k)))) <|
  .seq (rename countReg Counters.labels) <|
  .seq (.op (.copy 8 4)) (.op (.const 0 (.word 0)))

theorem count_bounds (b : Board n m (Fin q) (Fin k)) :
    let js := tests (List.finRange m) b.is
    Nat.clog 2 (2*js.length) ≤ rounds js b.K ∧ rounds js b.K ≤ b.turns := by
  intro js
  have one := b.lower
  have pos : 0 < fuel b.K := by
    have ex := pow_unbounded_of_one_lt b.K (show (1:ℝ) < 2 by norm_num)
    have lt : b.K < 2^fuel b.K := Nat.find_spec ex
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,pow_zero] at lt
    exact one.not_gt lt
  constructor
  · have large := one_le_mul_of_one_le_of_one_le one one
    rw [rounds,← Nat.cast_le (α := ℝ)]
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) large).trans (Nat.le_ceil _)
  unfold turns limit
  dsimp [js]
  omega

set_option exponentiation.threshold 4096 in
theorem cap_fit (n : ℕ) : 5*(bits n^onlineExponent)^3 < 2^ticketWidth n := by
  have h := bits_pos n
  calc
    _ ≤ 2^3*((2^bits n)^onlineExponent)^3 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := bits n)).le _) _)
    _ < _ := by
      rw [← pow_mul,← pow_mul,← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      unfold ticketWidth onlineExponent
      omega

def countTime (n : ℕ) := 8*(5*(bits n^onlineExponent)^3)+20

theorem Loaded.countdown (h : Loaded p w y b) (cond : b.Conditions onlineExponent)
    (param : (parameter k : ℝ) = b.K) :
    ∃ t, Cslib.GenericRAM.ExecWithin w (setCount m k) y.2 t (countTime n) ∧
      Playing p w b b.turns (b.startState h.ne) t := by
  let js := tests (List.finRange m) b.is
  let L := rounds js b.K
  have cap : b.turns ≤ 5*(bits n^onlineExponent)^3 := cond.cap
  obtain ⟨lg,le⟩ := count_bounds b
  have fit : L < 2^w := (le.trans cap).trans_lt ((cap_fit n).trans_le
    (Nat.pow_le_pow_right (by decide) h.wide))
  have total : js.length = m+q := by simp [js,RealCut.tests,h.tests]
  have high := h.pending.held.regions.2
  have room := h.room
  have enough : m+q < 2^w := by omega
  have one : 1 < 2^w := by have := b.hn; omega
  let s := ((((y.2.set 0 (.inl m)).set 0 (.inl (m+q))).set 0 (.inr (↑(m+q : ℕ):ℝ))).set 1 (.inl 1)).set 5
    (.inr (parameter k : ℝ))
  have qreg : y.2.regs 17 = .inl q := h.result.packed.tests
  have input : (view countReg s).regs 0 = .inr (js.length:ℝ) := by rw [total]; rfl
  obtain ⟨u,go,out,mem⟩ := Counters.labels_spec js input rfl
    (show (view countReg s).regs 5 = .inr b.K from congrArg Sum.inr param) (lg.trans_lt fit) fit
  let d := merge countReg s u
  have idx : d.regs 4 = .inl L := (Registers.read countReg s u 4).trans out
  let t := (d.set 8 (.inl L)).set 0 (.inl 0)
  have result : Cslib.GenericRAM.ExecWithin w (setCount m k) y.2 t (countTime n) := by
    refine ⟨1+(1+(1+(1+(1+((4*Nat.clog 2 (2*js.length)+4*L+13)+(1+1)))))),?_,
      (exec_word (by omega : m < 2^w)).seq <| (exec_wordAdd (x := y.2.set 0 (.inl m)) (u := m) (a := 0) (b := 17) rfl (by exact qreg) enough).seq <|
      (exec_toField (a := 0) rfl enough).seq <| (exec_word one).seq <|
      (exec_rational w (parameter k)).seq <| (Registers.exec countReg (x := s) go).seq <|
      (exec_copy (s := d) idx fit).seq (exec_word (Nat.two_pow_pos w))⟩
    change Nat.clog 2 (2*js.length) ≤ L at lg
    change L ≤ b.turns at le
    unfold countTime
    omega
  have ready : Pending p w (t.regs 8,t) b (b.opening h.ne) :=
    h.pending.restore (Frame.saved result 17 (by rfl)) (Frame.saved result 18 (by rfl)) mem
  have eq : (b.startState h.ne).labels.length = L := List.length_finRange
  exact ⟨_,result,ready.held,rfl,congrArg Sum.inl eq.symm,eq.symm ▸ fit,cond.safe h.ne,fun _ => ready⟩

end UniformCut.RAM.Numerical.Board
