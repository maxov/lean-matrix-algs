/-
  Deterministic outer scale search. Each call either improves the incumbent
  by a factor of at least two or supplies a certificate for that incumbent.
  The incumbent type can carry the current cut and any retained algorithm
  state. Neither a minimizing cut nor a logarithm operation is required.

  The count n in a completed run counts improvements. The final certificate
  consumes one more oracle call. Taking K to be twice the quality of the cut
  family matches the initializer bound in the lecture.
-/
import Algorithms.Cut.Common.Theory.Certificate

namespace UniformCut.Search
open Std Lean.Grind

variable {X R : Type}

/-- A completed run retains the evidence for each improvement and for stopping.
    Choosing a relation here permits different valid outputs at the same state. -/
inductive Run (GoodStep : X → X → Prop) (Done : X → Prop) : X → Nat → X → Prop where
  | stop {x} : Done x → Run GoodStep Done x 0 x
  | step {x z y n} : GoodStep x z → Run GoodStep Done z n y → Run GoodStep Done x (n+1) y

/-- Prefixes include unfinished runs, so their length bound also rules out
    infinite strings of improvements. -/
inductive Prefix (GoodStep : X → X → Prop) : X → Nat → X → Prop where
  | nil {x} : Prefix GoodStep x 0 x
  | step {x z y n} : GoodStep x z → Prefix GoodStep z n y → Prefix GoodStep x (n+1) y

variable {GoodStep : X → X → Prop} {Done : X → Prop} {x y : X} {n : Nat}

theorem Run.ends (run : Run GoodStep Done x n y) : Prefix GoodStep x n y ∧ Done y := by
  induction run with
  | stop h => exact ⟨.nil,h⟩
  | step h _ ih => exact ⟨.step h ih.1,ih.2⟩

/-- A deterministic implementation can use a next-state function.
    A response of none certifies the incumbent. An output of none from
    execute itself means that the available number of calls was exhausted. -/
def execute (next : X → Option X) : Nat → X → Option (Nat × X)
  | 0, _ => none
  | fuel + 1, x =>
    match next x with
    | none => some (0,x)
    | some z => (execute next fuel z).map (fun p => (p.1 + 1,p.2))

theorem Run.execute_of_lt (next : X → Option X) (fuel : Nat)
    (run : Run (fun x z => next x = some z) (fun x => next x = none) x n y)
    (enough : n < fuel) : execute next fuel x = some (n,y) := by
  induction run generalizing fuel with
  | stop h =>
    cases fuel with
    | zero => omega
    | succ k => simp only [execute,h]
  | step h _ ih =>
    cases fuel with
    | zero => omega
    | succ k => simp only [execute,h,ih k (by omega),Option.map]

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Correctness is required only at states no worse than the initializer. -/
structure Oracle (F : X → R) (initial : X) (A : R)
    (GoodStep : X → X → Prop) (Done : X → Prop) : Prop where
  offer : ∀ x, F x ≤ F initial → (∃ z, GoodStep x z) ∨ Done x
  improve : ∀ x z, F x ≤ F initial → GoodStep x z → 2 * F z ≤ F x
  certify : ∀ x, F x ≤ F initial → Done x → ∀ y, F x ≤ 8528 * A * F y

variable {F : X → R} {initial : X} {A K : R} {fuel : Nat}

/-- The complete geometric decay inequality holds for every legal prefix. -/
theorem Prefix.decay (path : Prefix GoodStep x n y)
    (pos : ∀ z, 0 < F z) (oracle : Oracle F initial A GoodStep Done)
    (current : F x ≤ F initial) :
    F y ≤ F initial ∧ 2^n * F y ≤ F x := by
  induction path with
  | nil => rw [Semiring.pow_zero]; exact ⟨current,by grind⟩
  | @step x z y n step _ ih =>
    have h := oracle.improve x z current step
    have p := pos z
    obtain ⟨cy,prev⟩ := ih (by grind)
    rw [Semiring.pow_succ]
    exact ⟨cy,by grind⟩

theorem Prefix.factor (path : Prefix GoodStep initial n y)
    (pos : ∀ z, 0 < F z) (oracle : Oracle F initial A GoodStep Done)
    (start : ∀ z, F initial ≤ K * F z) : (2:R)^n ≤ K := by
  have h := (path.decay pos oracle (by grind)).2
  have k := start y
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (pos y)).mp
  exact IsPreorder.le_trans _ _ _ h k

private theorem two_pow_mono {a b : Nat} (h : a ≤ b) : (2:R)^a ≤ (2:R)^b := by
  have nn (m : Nat) : 0 ≤ (2:R)^m := by
    induction m with
    | zero => rw [Semiring.pow_zero]; grind
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih (by grind)
  induction b with
  | zero => have : a = 0 := by omega
            rw [this]; grind
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]; exact IsPreorder.le_refl _
    · have p := ih (by omega)
      have q := nn b
      have r := OrderedRing.mul_le_mul_of_nonneg_left (show (1:R) ≤ 2 by grind) q
      rw [Semiring.mul_one] at r
      rw [Semiring.pow_succ]
      exact IsPreorder.le_trans _ _ _ p r

/-- Strictly fewer than fuel improvements, hence at most fuel calls even
    counting the final Done response. This applies regardless of choices. -/
theorem Prefix.length_lt (path : Prefix GoodStep initial n y)
    (pos : ∀ z, 0 < F z) (oracle : Oracle F initial A GoodStep Done)
    (start : ∀ z, F initial ≤ K * F z) (budget : K < 2^fuel) : n < fuel := by
  have k := path.factor pos oracle start
  by_cases h : fuel ≤ n
  · have p := two_pow_mono (R:=R) h
    exact False.elim (Preorder.lt_irrefl K
      (Preorder.lt_of_lt_of_le budget (IsPreorder.le_trans _ _ _ p k)))
  · omega

theorem Run.correct (run : Run GoodStep Done initial n y)
    (pos : ∀ z, 0 < F z) (oracle : Oracle F initial A GoodStep Done) :
    ∀ z, F y ≤ 8528 * A * F z :=
  oracle.certify y (run.ends.1.decay pos oracle (by grind)).1 run.ends.2

/-- No arbitrary minimum is used in this induction. If even the current
    state were too costly for the remaining fuel, the invariant would fail
    on that state itself at fuel zero. -/
theorem exists_from (pos : ∀ z, 0 < F z) (oracle : Oracle F initial A GoodStep Done)
    (current : F x ≤ F initial) (room : ∀ y, F x < 2^fuel * F y) :
    ∃ n y, Run GoodStep Done x n y := by
  induction fuel generalizing x with
  | zero =>
    have h := room x
    rw [Semiring.pow_zero] at h
    grind
  | succ k ih =>
    rcases oracle.offer x current with ⟨z,step⟩ | certificate
    · have gain := oracle.improve x z current step
      have p := pos z
      have room' : ∀ y, F z < 2^k * F y := by
        intro y
        have r := room y
        rw [Semiring.pow_succ] at r
        grind
      obtain ⟨n,y,path⟩ := ih (x:=z) (by grind) room'
      exact ⟨n+1,y,.step step path⟩
    · exact ⟨0,x,.stop certificate⟩

/-- Full bounded search with explicit certificates for each oracle response.
    Positivity and the initializer inequality already imply 1 ≤ K. -/
theorem bounded (F : X → R) (initial : X) (A K : R) (fuel : Nat)
    (pos : ∀ x, 0 < F x) (start : ∀ y, F initial ≤ K * F y)
    (budget : K < 2^fuel) (oracle : Oracle F initial A GoodStep Done) :
    ∃ n y, Run GoodStep Done initial n y ∧ n < fuel ∧ (2:R)^n ≤ K ∧
      ∀ z, F y ≤ 8528 * A * F z := by
  have room (y : X) : F initial < 2^fuel * F y :=
    Preorder.lt_of_le_of_lt (start y) (OrderedRing.mul_lt_mul_of_pos_right budget (pos y))
  obtain ⟨n,y,run⟩ := exists_from pos oracle (by grind) room
  exact ⟨n,y,run,run.ends.1.length_lt pos oracle start budget,
    run.ends.1.factor pos oracle start,run.correct pos oracle⟩

/-- Specialization for callers whose threshold theorem returns the two
    scalar alternatives directly. -/
theorem approximate (F : X → R) (initial : X) (A K : R) (fuel : Nat)
    (pos : ∀ x, 0 < F x) (start : ∀ y, F initial ≤ K * F y)
    (budget : K < 2^fuel)
    (offer : ∀ x, F x ≤ F initial →
      (∃ z, 2 * F z ≤ F x) ∨ (∀ y, F x ≤ 8528 * A * F y)) :
    ∃ n y, Run (fun x z => 2 * F z ≤ F x) (fun x => ∀ z, F x ≤ 8528 * A * F z)
      initial n y ∧ n < fuel ∧ (2:R)^n ≤ K ∧ ∀ z, F y ≤ 8528 * A * F z :=
  bounded F initial A K fuel pos start budget ⟨offer,fun _ _ _ h => h,fun _ _ h => h⟩

/-- A programmed deterministic oracle always finishes on the indicated budget. -/
theorem execute_correct (F : X → R) (initial : X) (A K : R) (fuel : Nat)
    (next : X → Option X)
    (pos : ∀ x, 0 < F x) (start : ∀ y, F initial ≤ K * F y)
    (budget : K < 2^fuel)
    (improve : ∀ x z, F x ≤ F initial → next x = some z → 2 * F z ≤ F x)
    (certify : ∀ x, F x ≤ F initial → next x = none → ∀ z, F x ≤ 8528*A*F z) :
    ∃ n y, execute next fuel initial = some (n,y) ∧ n < fuel ∧ (2:R)^n ≤ K ∧
      ∀ z, F y ≤ 8528 * A * F z := by
  have oracle : Oracle F initial A (fun x z => next x = some z) (fun x => next x = none) := by
    refine ⟨?_, improve, certify⟩
    intro x _
    cases next x with
    | none => exact Or.inr rfl
    | some z => exact Or.inl ⟨z,rfl⟩
  obtain ⟨n,y,run,lt,rest⟩ := bounded F initial A K fuel pos start budget oracle
  exact ⟨n,y,run.execute_of_lt next fuel lt,lt,rest⟩

end UniformCut.Search
