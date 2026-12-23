import Applications.Cut.Uniform.Game.FrameRun

/-! Count actual pricing and postprocessing instructions on a supplied
sequence of solves. The outer planner, solve calls and frame production
are separate from these two programs. Idle slots execute neither program. -/
namespace UniformCut.Game
open Sides RealCut Observed SparseTests SparseTests.RAM Work
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n m q w : ℕ} {T L : Type} {src dst : Fin m → Fin n}
  {G : Graph (List.finRange n) (List.finRange m) src dst}
  {test : Fin q → Side ℝ (List.finRange n)} {ls : List L}
  {owner : L → Fin n → Option (Fin q)}

variable (B : Tape.Engine G (Fin m ⊕ Fin q) T)
  (lay : Layout (List.finRange n) (List.finRange q) test ls owner)
  (bj : B.js = RealCut.tests (List.finRange m) (List.finRange q))
  (bq : B.q = Persistent.tests (List.finRange n) (List.finRange m) src dst B.u test)
  (bb : B.base = uniform (List.finRange m))

local notation "xs" => entries (List.finRange m) src dst ls owner
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

def Calls (B : Tape.Engine G (Fin m ⊕ Fin q) T) (ls : List L) (owner : L → Fin n → Option (Fin q))
    (d c : ℕ) (τ : ℝ) (s t : State n m q T) (z : Draw (Fin n)) (w j : ℕ) : Prop :=
  let p := MatchTurn.experiment (Fin n) (vs).length d c τ
  let l := entries es src dst ls owner
  if s.labels.isEmpty then t = s ∧ j = 0
  else ∃ a b, j = a+b ∧
    ExecutesSlice (M := real) w (priceFromWeights.program 21)
      (.initList (.inl 0) (vectorEnc.encode (List.ofFn (pack s.w)) ++ (stream l B.u).raw))
      (vectorEnc.encode (List.ofFn (B.plan s).lam)) a ∧
    ((∃ hit : Tape.Found (B.plan s) p z,
      let f := Tape.power (B.plan s) (p.start z) ((Tape.hitIndex hit).val+1)
      t.w = s.w ∧ t.labels = s.labels ∧
      ExecutesSlice (M := real) w (GraphAlgorithms.Sweep.ordered.program 19)
        (.initList (.inl 0) (GraphAlgorithms.Sweep.orderedEnc.encode
          (GraphAlgorithms.Sweep.request (caps B s) f,RealCut.factor vs)))
        (vectorEnc.encode (List.ofFn (GraphAlgorithms.Cut.indicator t.X.val.toFinset))) b) ∨
    (¬ Tape.Found (B.plan s) p z ∧ t.X = s.X ∧ t.labels = s.labels.tail ∧
      ExecutesSlice (M := real) w (fast.program 21)
        (.initList (.inl 0) (batchEnc.encode
          (measured l B.u B.K s.w (Tape.sample (B.plan s) p z) (vs).length d c)))
        (vectorEnc.encode (List.ofFn (pack t.w))) b))

def overhead (n m q z d c : ℕ) :=
  18*(m+q)+13*m+48*z+71 + max (109*n+41*m+19*(n*Nat.log 2 n)+62)
    (27*(m+q)+49*m+62*z+59*medianCost n m d c+131)

theorem overhead_le {z : ℕ} (hn : 2 ≤ n) (d c s sdd : ℕ) :
    overhead n m q z d c ≤ 64 * callCost n m (m+q) z s d c sdd := by
  have lg : Nat.log 2 n ≤ depth n :=
    ((Nat.log_mono_right (b := 2) (Work.width n).le).trans_eq
      (Nat.log_pow (by decide) (bits n))).trans (by unfold depth; omega)
  have low : n*Nat.log 2 n ≤ sweepCost n m :=
    (Nat.mul_le_mul_left _ (lg.trans (Nat.le_succ _))).trans (Nat.le_add_right ..)
  unfold overhead callCost
  omega

include lay bj bq bb in
theorem call (s : State n m q T) (d c : ℕ) (τ : ℝ) (z : Draw (Fin n))
    (density : m ≤ n^2)
    (wide : Cslib.WordRAM.logWidth 10 (volume n m q (xs).length d c) ≤ w) :
    let p := MatchTurn.experiment (Fin n) (vs).length d c τ
    ∃ j, Calls B ls owner d c τ s (B.turn p s z) z w j ∧
      j ≤ overhead n m q (xs).length d c := by
  let p := MatchTurn.experiment (Fin n) (vs).length d c τ
  dsimp only [Calls]
  cases queue : s.labels with
  | nil =>
    exact ⟨0,by simp [Tape.Engine.turn,queue],Nat.zero_le _⟩
  | cons a rest =>
    obtain ⟨i,price,le⟩ := quotation B lay bj bq bb s d c wide
    simp only [List.isEmpty_cons,Bool.false_eq_true,overhead]
    by_cases h : Tape.Found (B.plan s) p z
    · have small : Cslib.WordRAM.logWidth 10 (n+m) ≤ w := by
        apply le_trans _ wide
        unfold Cslib.WordRAM.logWidth
        apply Nat.mul_le_mul_left
        apply Nat.add_le_add_right
        apply Nat.log_mono_right
        dsimp only [volume]
        omega
      obtain ⟨j,run,cost⟩ := hit_time B s d c τ z density h queue small
      have eq := B.turn_hit p queue h
      exact ⟨i+j,⟨_,_,rfl,price,.inl ⟨h,by rw [B.turn_hit _ queue h],(congrArg Tape.State.labels eq).trans queue,run⟩⟩,
        Nat.add_le_add le (cost.trans (le_max_left ..))⟩
    · obtain ⟨j,run,cost⟩ := miss_time B lay bq s d c τ z h queue wide
      have eq := B.turn_miss p queue h
      exact ⟨i+j,⟨_,_,rfl,price,.inr ⟨h,by rw [B.turn_miss _ queue h]; rfl,
        congrArg Tape.State.labels eq,run⟩⟩,
        Nat.add_le_add le (cost.trans (le_max_right ..))⟩

end
end UniformCut.Game
