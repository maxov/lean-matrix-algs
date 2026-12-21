import Discrepancy.Trajectory
import RAMLib.Algebraic.Arithmetic
import RAMLib.Algebraic.Array
import RAMLib.Algebraic.Function
import RAMLib.Algebraic.Order

/-! Test a candidate's potential decrease on Frontier. Both the exact-real and
rational machines take three field elements and return a field-valued flag.
The computation of the operands is separate from this comparison. -/

namespace MatrixDiscrepancy.Algorithm.TrialTest
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

variable {K : Type} [Field K] [LinearOrder K]

abbrev enc : ValueEncoding (ordered K) (K × K × K) :=
  encProd encField (encProd encField encField)

def decision (x : K × K × K) : K := if x.2.2 ≤ x.1 - x.2.1 then 1 else 0

def entry : Rep (ordered K) 3 (K × K × K) := fun w x s =>
  4 ≤ w ∧ s.regs 0 = .inl 0 ∧ s.mem 0 = .inr x.1 ∧
    s.mem 1 = .inr x.2.1 ∧ s.mem 2 = .inr x.2.2

def ready : Rep (ordered K) 3 (K × K × K) := fun w x s =>
  4 ≤ w ∧ s.regs 0 = .inl 3 ∧ s.regs 1 = .inr (x.1 - x.2.1) ∧ s.regs 2 = .inr x.2.2

def setup : Code (ordered K) 3 :=
  .seq (.op (.load 1 0)) <| .seq (.op (.const 2 (.word 1))) <|
  .seq (.op (.load 2 2)) <| .seq (.op (.alu .sub 1 ![1,2])) <|
  .seq (.op (.const 2 (.word 2))) <| .seq (.op (.load 2 2)) (.op (.const 0 (.word 3)))

def choose : Code (ordered K) 3 :=
  .branch (.test .lt ![1,2]) (.op (.const 1 (.rational 0))) (.op (.const 1 (.rational 1)))

def program : Code (ordered K) 3 := .seq setup (.seq choose (.op (.store 0 1)))

theorem setup_spec : Realizes (setup (K := K)) entry ready id (fun _ => 7) (Frame Set.univ ∅) := by
  rintro w ⟨v, u, c⟩ s ⟨wide, ptr, hv, hu, hc⟩
  have room := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  have h1 : 1 < 2^w := by omega
  have h2 : 2 < 2^w := by omega
  have h3 : 3 < 2^w := by omega
  have first := exec_read (dst := 1) ptr hv (Nat.two_pow_pos w) rfl
  have second := exec_read (s := (s.set 1 (.inr v)).set 2 (.inl 1))
    (dst := 2) (addr := 2) (v := .inr u) rfl hu h1 rfl
  have diff := exec_sub (s := ((s.set 1 (.inr v)).set 2 (.inl 1)).set 2 (.inr u))
    (w := w) (dst := 1) (a := 1) (b := 2) (x := v) (y := u) rfl rfl
  let d := ((((s.set 1 (.inr v)).set 2 (.inl 1)).set 2 (.inr u)).set 1
    (.inr (v-u))).set 2 (.inl 2)
  have third := exec_read (s := d) (dst := 2) (addr := 2) (v := .inr c) rfl hc h2 rfl
  refine ⟨_, (first.seq ((exec_word (dst := 2) h1).seq (second.seq (diff.seq
    ((exec_word (dst := 2) h2).seq (third.seq (exec_word (dst := 0) h3))))))).within,
    ⟨wide, rfl, rfl, rfl⟩, ⟨by simp, fun _ _ => rfl⟩⟩

def flag : Rep (ordered K) 3 K := fun w y s =>
  4 ≤ w ∧ s.regs 0 = .inl 3 ∧ s.regs 1 = .inr y

theorem choose_spec : Realizes (choose (K := K)) ready flag decision (fun _ => 3)
    (Frame {1} ∅) := by
  let reject (x : K × K × K) := decide (x.1 - x.2.1 < x.2.2)
  have branch : Realizes choose ready flag (fun x => if reject x then (0:K) else 1)
      (fun x => if reject x then 1 + 1 else 1 + 2) (Frame {1} ∅) := by
    apply Realizes.branch (T := fun _ => 1) (V := fun _ => 1) reject
    · rintro w x s ⟨_, _, sub, threshold⟩
      simp [Cond.eval, ordered, model, admissible, evalTest, Fin.forall_fin_two, sub, threshold, reject]
    · rintro w x s ⟨⟨wide, ptr, _⟩, _⟩
      exact ⟨_, exec_zero.within, ⟨wide, ptr, rfl⟩, Frame.set ..⟩
    · rintro w x s ⟨⟨wide, ptr, _⟩, _⟩
      exact ⟨_, exec_one.within, ⟨wide, ptr, rfl⟩, Frame.set ..⟩
  have eq : decision = (fun x => if reject x then (0:K) else 1) := by
    funext x
    simp [decision, reject, ← not_lt, ite_not]
  rw [eq]
  exact branch.mono fun _ => by split <;> decide

theorem save_spec : Realizes (M := ordered K) (.op (.store 0 1)) flag (slice 0 encField)
    id (fun _ => 1) (Frame ∅ {3}) := by
  rintro w x s ⟨wide, ptr, value⟩
  have room := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  have fit : 3 < 2^w := by omega
  have run := Exec.store (k := w) (x := s) (addr := 0) (src := 1) (a := 3)
    (by simp [ordered, model, address, ptr, fit]) (by simp [ordered, model, admissible, value])
  refine ⟨_, run.within, ⟨3, ptr, fit, ?_, ?_, ?_⟩, Frame.write ..⟩
  · simp; omega
  · simp [OutputsSlice, Data.write, value]
  · simp [admissible]

theorem spec : Realizes (program (K := K)) entry (slice 0 encField) decision (fun _ => 11)
    (Frame Set.univ {3}) := by
  simpa [program] using (setup_spec (K := K)).compFrame (choose_spec.compFrame save_spec)

theorem init (x : K × K × K) (w : ℕ) (wide : 4 ≤ w) :
    entry w x (State.initList (M := ordered K) (.inl 0) (enc.encode x)).data := by
  refine ⟨wide, rfl, ?_, ?_, ?_⟩ <;> simp [enc, State.initList, Data.init]

theorem run (x : K × K × K) (w : ℕ) (wide : 4 ≤ w) :
    ∃ n, ExecutesSlice w ((program (K := K)).program 0)
      (.initList (.inl 0) (enc.encode x)) (encField.encode (decision x)) n ∧ n ≤ 12 := by
  exact spec.executesSlice (init x w wide)
    (lt_of_lt_of_le (by simp [program, setup, choose] : (program (K := K)).size < 2^4)
      (Nat.pow_le_pow_right (by decide) wide))

theorem work : UniformComputableInOLogWord enc encField (decision (K := K))
    enc.size (fun _ => 1) := by
  apply spec.work (k := 4) (c := 12) (by decide) (by simp [program, setup, choose]) (by decide)
  · exact fun a w hw _ => init a w ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)
  · exact fun _ => le_rfl

theorem real_work : RealComputableInO (decision (K := ℝ)) (fun _ => 1) := work

-- Equality takes the successful path. Rejection takes one fewer control step.
example : ∃ n, ExecutesSlice (M := ordered ℚ) 4 (program.program 0)
    (.initList (.inl 0) [.inr 5, .inr 3, .inr 2]) [.inr 1] n ∧ n ≤ 12 := by
  simpa [enc, decision, show (2:ℚ) ≤ 5 - 3 by norm_num] using run ((5:ℚ),3,2) 4 le_rfl

example : ∃ n, ExecutesSlice (M := ordered ℚ) 4 (program.program 0)
    (.initList (.inl 0) [.inr 5, .inr 3, .inr 4]) [.inr 0] n ∧ n ≤ 12 := by
  simpa [enc, decision, show ¬(4:ℚ) ≤ 5 - 3 by norm_num] using run ((5:ℚ),3,4) 4 le_rfl

end MatrixDiscrepancy.Algorithm.TrialTest

namespace MatrixDiscrepancy.Algorithm
open StepCount
namespace Input
variable {n d r : ℕ} (a : Input n d r)

open Cslib.GenericRAM (ExecutesSlice)
open Cslib.GenericRAM.Algebraic

/-- Both accepted and rejected candidates have rational comparison operands.
Both machines start with three operands in memory. The flag at address three
includes equality as a success. The time bound includes the final halt. -/
theorem trial_test (pick : a.Choose) {y : a.Space}
    (hy : Visited (a.searcher pick) (limit n d) a.initial y)
    {k : ℕ} {t : Bool × a.Space} (ht : t ∈ (a.searcher pick).trials y k) :
    ∃ v w c : ℚ, (v : ℝ) = y.pot ∧ (w : ℝ) = t.2.pot ∧
      (c : ℝ) = (if t.1 then 1 else step k ^ 2 / (500 * (limit n d : ℝ))) ∧
      ((a.searcher pick).test y k t = true ↔ c ≤ v - w) ∧
      ∀ width ≥ 4,
        (∃ ticks, ExecutesSlice (M := RAMLib.Algebraic.ordered ℚ) width (TrialTest.program.program 0)
          (.initList (.inl 0) (TrialTest.enc.encode (v,w,c)))
          (encField.encode (if (a.searcher pick).test y k t then (1:ℚ) else 0)) ticks ∧
          ticks ≤ 12) ∧
        (∃ ticks, ExecutesSlice (M := real) width (TrialTest.program.program 0)
          (.initList (.inl 0) (TrialTest.enc.encode ((v:ℝ),(w:ℝ),(c:ℝ))))
          (encReal.encode (if (a.searcher pick).test y k t then 1 else 0)) ticks ∧
          ticks ≤ 12) := by
  have s := a.visited_rational pick hy
  obtain ⟨v,hv⟩ := s.potential
  obtain ⟨w,hw⟩ := (s.candidate (parameters n d r) pick ht).potential
  let c : ℚ := if t.1 then 1 else (1 / 2^k)^2 / (500 * limit n d)
  have hc : (c : ℝ) = (if t.1 then 1 else step k ^ 2 / (500 * (limit n d : ℝ))) := by
    simp [c, step, apply_ite Rat.cast]
  have he : (a.searcher pick).test y k t = true ↔ c ≤ v - w := by
    rw [← Rat.cast_le (K := ℝ), Rat.cast_sub, hv, hw, hc]
    exact (certified (parameters n d r) pick).exact_test y k t ht
  refine ⟨v,w,c,hv,hw,hc,he,?_⟩
  intro width wide
  constructor
  · simpa only [TrialTest.decision, he] using TrialTest.run (v,w,c) width wide
  · simpa only [TrialTest.decision, he, ← Rat.cast_sub, Rat.cast_le] using
      TrialTest.run ((v:ℝ),(w:ℝ),(c:ℝ)) width wide

end Input
end MatrixDiscrepancy.Algorithm
