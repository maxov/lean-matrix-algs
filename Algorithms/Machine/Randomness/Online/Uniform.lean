module
public import Algorithms.Machine.Randomness.Online.Assembly
public import Algorithms.Foundations.Probability.Modulo
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Scan
public import Algorithms.Machine.RAM.Realization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed flat program for uniform sampling by rejection. Register 2
contains the live range, register 5 the digit cardinality, register 1
the unit. Only registers 8 (answer) and 9 (threshold) may change. -/
@[expose] public section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Random Random.Modulo Flat
noncomputable section

def Score.risk {α : Type} (v : Score α) : ℝ := if v.deadline then 1 else 0

theorem Score.risk_nn {α : Type} (v : Score α) : 0 ≤ v.risk := by
  unfold risk; split <;> simp

namespace Uniform
variable {s : Source} {d pc i H T : ℕ} {p : Program 24} {x : Data 24} {v : Score (Exit 24)}

def prepare : CPU 24 :=
  .seq (.op (.alu .wordDiv 9 ![5,2])) <|
  .seq (.op (.alu .wordMul 9 ![2,9])) <|
  .seq (.op (.alu .wordSub 9 ![9,1])) (.op (.copy 8 5))

def again : Block 24 := .loop (belowLength 9 8) (.draw 8)
def finish : CPU 24 := .op (.alu .wordMod 8 ![8,2])
def sample : Block 24 := .seq (.cpu prepare) (.seq again (.cpu finish))

def state (x : Data 24) (d R j : ℕ) :=
  (x.set 9 (.inl (limit d R-1))).set 8 (.inl j)

structure Input (s : Source) (d : ℕ) (x : Data 24) : Prop where
  pos : 0 < d
  room : 2*d ≤ 2^s.bits
  one : x.regs 1 = .inl 1
  size : x.regs 2 = .inl d
  digits : x.regs 5 = .inl (2^s.bits)

theorem start (h : Input s d x) :
    GenericRAM.Exec s.width prepare x (state x d (2^s.bits) (2^s.bits)) 4 := by
  have wide := s.fits
  have room := h.room
  have le : limit d (2^s.bits) < 2^s.width := fits.trans_lt wide
  have pos := positive h.pos (show d ≤ 2^s.bits by omega)
  have run := thenDo 3 (exec_wordDiv (dst := 9) h.digits h.size wide (by omega) h.pos) <|
    thenDo 2 (exec_wordMul (dst := 9) (i := d) (j := 2^s.bits/d) (a := 2) (b := 9)
      (by exact h.size) rfl (by omega) ((Nat.div_le_self ..).trans_lt wide) le) <|
    thenDo 1 (exec_wordSub (dst := 9) (i := limit d (2^s.bits)) (j := 1)
      (a := 9) (b := 1) rfl (by exact h.one) le pos)
      (exec_copy (dst := 8) (a := 5) (n := 2^s.bits) (by exact h.digits) wide)
  simpa only [state,GenericRAM.Data.set,Function.update_idem] using! run

theorem test (h : Input s d x) (le : i ≤ 2^s.bits) :
    (belowLength 9 8).eval s.width (state x d (2^s.bits) i) =
      some (decide (limit d (2^s.bits) ≤ i)) := by
  have room := h.room
  have pos := positive h.pos (show d ≤ 2^s.bits by omega)
  have fit := (fits (d := d)).trans_lt s.fits
  rw [wordLt_eval (by omega : limit d (2^s.bits)-1 < 2^s.width) (le.trans_lt s.fits) rfl rfl]
  simp only [show limit d (2^s.bits)-1 < i ↔ limit d (2^s.bits) ≤ i by omega]

theorem last (h : Input s d x) (le : i ≤ 2^s.bits) :
    GenericRAM.Exec s.width finish (state x d (2^s.bits) i)
      (state x d (2^s.bits) (i%d)) 1 := by
  have room := h.room
  have wide := s.fits
  have run := exec_wordMod (dst := 8) (s := state x d (2^s.bits) i) (a := 8)
    (b := 2) rfl (by exact h.size) (le.trans_lt wide) (by omega : d < 2^s.width) h.pos
  simpa only [state,GenericRAM.Data.set,Function.update_idem] using! run


def loss (s : Source) (d : ℕ) (v : Score (Exit 24)) := d/(↑(2^s.bits:ℕ):ℝ)*v.risk

theorem loss_nn (s : Source) (d : ℕ) (v : Score (Exit 24)) : 0 ≤ loss s d v :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) v.risk_nn

def attempt (s : Source) (v : Score (Exit 24)) := v.pay (s.cost+3) 1

private theorem repeat_bound (h : Input s d x) (run : Placed s p pc again)
    (f : Fin d → ℝ) (done : ∀ j : Fin d, 0 ≤ f j)
    (ok : ∀ j : s.Digit, j.val < limit d (2^s.bits) → Bound (step s p) v
      (pc,state x d (2^s.bits) j.val) H (2+T) (f (residue h.pos j.val)))
    (le : i ≤ 2^s.bits) (retry : limit d (2^s.bits) ≤ i) :
    Bound (step s p) v (pc,state x d (2^s.bits) i) H (s.cost+5+T)
      (mean f + 2*attempt s v + loss s d v) := by
  let : NeZero d := ⟨h.pos.ne'⟩
  have nf : 0 ≤ mean f :=
    (mean_const (α := Fin d) 0).ge.trans
      (mean_mono fun j => done j)
  have fee : 0 ≤ attempt s v := v.pay_nn ..
  have nn := add_nonneg (add_nonneg nf (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) fee)) (loss_nn s d v)
  change Placed s p pc (.loop (belowLength 9 8) (.draw 8)) at run
  induction H generalizing i with
  | zero =>
    refine ⟨nn,fun t ht guard => ?_⟩
    have slow := Bool.eq_false_iff.mpr (show ¬v.deadline = true from
      fun e => by have := guard e; omega)
    rwa [Nat.eq_zero_of_le_zero ht,v.zero slow]
  | succ H ih =>
    let g (j : s.Digit) := if j.val < limit d (2^s.bits) then f (residue h.pos j.val)
      else mean f + 2*attempt s v + v.risk
    have payoff : mean g ≤ mean f + attempt s v + loss s d v :=
      Modulo.budget h.pos h.room f fee v.risk_nn g
        (fun j yes => by simp [g,yes]) (fun j no => by simp [g,no.not_gt])
    have child (j : s.Digit) :
        Bound (step s p) v (pc,state x d (2^s.bits) j.val) H (2+T) (g j) := by
      unfold g
      split
      · next yes =>
        exact (ok j yes).mono (Nat.le_succ H) le_rfl le_rfl
      next no =>
        by_cases hard : v.deadline = true
        · exact (Bound.late hard).mono le_rfl le_rfl (by
            rw [Score.risk,ite_eq_left hard]; linarith)
        have slow := Bool.eq_false_iff.mpr hard
        have rest := ih (i := j.val)
          (fun j e => (ok j e).mono (Nat.le_succ H) le_rfl le_rfl) j.isLt.le (by omega)
        exact (rest.relax slow).mono le_rfl le_rfl (by simp [loss,Score.risk,hard])
    have sub (j : s.Digit) : Bound (step s p) v
        (pc+2+1,(state x d (2^s.bits) i).set 8 (.inl j.val)) (H+1-1)
        (1+(2+T)) (v.pay 1 0 + g j) := by
      have eq : (state x d (2^s.bits) i).set 8 (.inl j.val) = state x d (2^s.bits) j.val := by
        simp [state,GenericRAM.Data.set]
      rw [eq]
      exact Bound.next run.back (child j)
    have go := run.enter ((test h le).trans (by simp [retry]))
    have b := Bound.next go (Bound.draw (H := H+1) run.body.request
      (f := fun j => v.pay 1 0 + g j) sub)
    refine b.mono le_rfl (by omega) ?_
    rw [mean_add,mean_const]
    unfold attempt Score.pay at payoff ⊢
    push_cast at *
    linarith

/-- The deadline allows one attempt. Its rejection probability is at most
d/R. In expectation retries cost at most two attempts in total. For an
untimed terminal test both overheads vanish. -/
theorem apply (h : Input s d x) (run : Placed s p pc sample)
    (f : Fin d → ℝ) (done : ∀ j : Fin d, Bound (step s p) v
      (pc+sample.size,state x d (2^s.bits) j.val) H T (f j)) :
    Bound (step s p) v (pc,x) H (s.cost+10+T)
      (mean f + v.pay (2*s.cost+13) 2 + loss s d v) := by
  let : NeZero d := ⟨h.pos.ne'⟩
  let g := fun j => v.pay 3 0 + f j
  have nn (j) : 0 ≤ g j := add_nonneg (v.pay_nn ..) (done j).nonneg
  have code := run.right.left
  let i := pc+prepare.size
  have ok (j : s.Digit) (yes : j.val < limit d (2^s.bits)) :
      Bound (step s p) v (i,state x d (2^s.bits) j.val) H (2+(1+T)) (g (residue h.pos j.val)) := by
    have exit := code.exit ((test h j.isLt.le).trans (by simp [yes]))
    have lastPath := run.right.right.cpu (last h j.isLt.le)
    have d₀ := done (residue h.pos j.val)
    rw [show pc+sample.size = pc+(Block.cpu prepare).size+again.size+finish.size by
      simp [sample,Block.size,add_assoc]] at d₀
    have b := Bound.chain exit (Bound.chain lastPath d₀)
    unfold g
    rw [← add_assoc (v.pay 2 0),← Score.pay_add] at b
    exact b
  have loop := repeat_bound h code g nn ok le_rfl fits
  have b := Bound.chain (run.left.cpu (start h)) loop
  refine b.mono le_rfl (by omega) ?_
  unfold g
  rw [mean_add,mean_const]
  unfold attempt Score.pay
  push_cast
  exact le_of_eq (by ring)

end Uniform
end
end RAMLib.Online
