import Algorithms.Graph.MaxFlow.Solver
import Algorithms.Graph.MaxFlow.Theory.Schedule

/-!
# Compute the inverse-accuracy scale from one field input

The running power of two and its exponent both stay in field registers.
Only the input address needs to fit a word. This also covers arbitrarily
small positive tolerances on the exact-real RAM.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Setup
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w q : ℕ} {s : Machine} {ε : ℝ}

def exponent (ε : ℝ) := Nat.clog 2 ⌈1/ε⌉₊

def inverse (ε : ℝ) := 2^exponent ε

theorem inverse_pos (ε : ℝ) : 0 < inverse ε := Nat.two_pow_pos _

theorem inverse_ge (ε : ℝ) : 1/ε ≤ inverse ε :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog Nat.one_lt_two _))

theorem inverse_lt (pos : 0 < ε) (hi : ε ≤ 1) : (inverse ε : ℝ) < 2/ε := by
  unfold inverse
  cases h : exponent ε with
  | zero =>
    norm_num
    rw [lt_div_iff₀ pos]
    linarith
  | succ k =>
    have lt : k < exponent ε := by omega
    rw [exponent,Nat.lt_clog_iff_pow_lt Nat.one_lt_two,Nat.lt_ceil] at lt
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)/ε = 1/ε*2 by ring]
    exact mul_lt_mul_of_pos_right lt (by norm_num)

def grow : Workspace.Program :=
  .loop (.test .lt ![4,3]) <|
    .seq (.op (.alu .add 4 ![4,4])) (.op (.alu .add 5 ![5,2]))

private structure State (ε : ℝ) (i : ℕ) (s : Machine) : Prop where
  input : s.regs 1 = .inr ε
  one : s.regs 2 = .inr 1
  threshold : s.regs 3 = .inr (1/ε)
  value : s.regs 4 = .inr (2^i)
  count : s.regs 5 = .inr i

private theorem grow_spec (w : ℕ) (i j : ℕ) (h : State ε i s) (eq : i+j = exponent ε) :
    ∃ t, Exec w grow s t (4*j+2) ∧ State ε (exponent ε) t ∧ t.mem = s.mem := by
  unfold grow
  induction j generalizing s i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    have no : ¬ (2:ℝ)^exponent ε < 1/ε := by
      simpa only [inverse,Nat.cast_pow,Nat.cast_ofNat,not_lt] using inverse_ge ε
    exact ⟨_,.loop_exit ((lt_eval w h.value h.threshold).trans
      (congrArg some (decide_eq_false no))),h,rfl⟩
  | succ j ih =>
    have lt : i < exponent ε := by omega
    rw [exponent,Nat.lt_clog_iff_pow_lt Nat.one_lt_two,Nat.lt_ceil] at lt
    push_cast at lt
    let a := s.set 4 (.inr (2^i+2^i))
    let d := a.set 5 (.inr ((i:ℝ)+1))
    have next : State ε (i+1) d := by
      exact ⟨h.input,h.one,h.threshold,by rw [pow_succ,mul_two]; rfl,by push_cast; rfl⟩
    obtain ⟨t,go,out,mem⟩ := ih (s := d) (i+1) next (by omega)
    rw [show 4*(j+1)+2 = (1+1)+(4*j+2)+2 by omega]
    exact ⟨_,.loop_iter ((lt_eval w h.value h.threshold).trans (congrArg some (decide_eq_true lt)))
      ((exec_add (dst := 4) h.value h.value).seq
        (exec_add (s := a) (dst := 5) (a := 5) (b := 2) h.count h.one)) go,out,mem⟩

def measure (q : ℕ) : Workspace.Program :=
  .seq (.op (.const 0 (.word q))) <| .seq (.op (.load 1 0)) <|
  .seq (.op (.const 2 (.rational 1))) <| .seq (.op (.alu .div 3 ![2,1])) <|
  .seq (.op (.const 4 (.rational 1))) <| .seq (.op (.const 5 (.rational 0))) grow

theorem measure_spec (pos : 0 < ε) (fit : q < 2^w) (input : s.mem q = .inr ε) :
    ∃ t, Exec w (measure q) s t (4*exponent ε+8) ∧ t.regs 1 = .inr ε ∧
      t.regs 2 = .inr 1 ∧ t.regs 4 = .inr (inverse ε : ℝ) ∧
      t.regs 5 = .inr ((inverse ε).log2 : ℝ) ∧ t.mem = s.mem := by
  let a := s.set 0 (.inl q)
  let d := (a.set 1 (.inr ε)).set 2 (.inr 1)
  let e := ((d.set 3 (.inr (1/ε))).set 4 (.inr 1)).set 5 (.inr 0)
  have h : State ε 0 e := ⟨rfl,rfl,rfl,by rw [pow_zero]; rfl,by rw [Nat.cast_zero]; rfl⟩
  obtain ⟨t,go,out,mem⟩ := grow_spec w 0 _ h (Nat.zero_add _)
  have read := exec_read (s := a) (dst := 1) (addr := 0) (v := .inr ε) rfl input fit rfl
  have div := exec_div (s := d) (w := w) (dst := 3) (a := 2) (b := 1)
    (x := 1) (y := ε) rfl rfl pos.ne'
  unfold measure
  rw [show 4*exponent ε+8 = 1+(1+(1+(1+(1+(1+(4*exponent ε+2))))) ) by omega]
  refine ⟨_,(exec_word fit).seq (read.seq (exec_one.seq (div.seq
    (exec_one.seq (exec_zero.seq go))))),out.input,out.one,?_,?_,mem⟩
  · simpa only [inverse,Nat.cast_pow,Nat.cast_ofNat] using out.value
  simp only [inverse,Nat.log2_eq_log_two,Nat.log_pow Nat.one_lt_two,out.count]

end GraphAlgorithms.Congestion.Network.MaxFlow.Setup
