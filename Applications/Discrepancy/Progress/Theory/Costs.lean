import Applications.Discrepancy.Progress.Theory.Run

/-! Count stopping checks, halving levels, generated candidates and tests
on the actual first-success path. These counts are independent of the
cost of producing candidates and evaluating their potentials. -/
namespace MatrixDiscrepancy.StepCount

universe u
variable {α : Type u}

structure Usage where
  checks : ℕ
  scales : ℕ
  listed : ℕ
  tested : ℕ

variable (m : Machine α) (x : α)

/-- Include the first passing test, if any. -/
def tests (k : ℕ) : List (Bool × α) → ℕ
  | [] => 0
  | t :: ts => if m.test x k t then 1 else tests k ts + 1

theorem tests_le (k : ℕ) (ts : List (Bool × α)) : tests m x k ts ≤ ts.length := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => rw [tests, List.length_cons]; split <;> omega

/-- Stop counting levels at exactly the same attempt as search. -/
def sweep : List ℕ → Usage
  | [] => ⟨0, 0, 0, 0⟩
  | k :: ks =>
    let ts := m.trials x k
    let tail := if (attempt m x k).isSome then ⟨0, 0, 0, 0⟩ else sweep ks
    ⟨0, tail.scales + 1, tail.listed + ts.length, tail.tested + tests m x k ts⟩

theorem sweep_bound (h : ∀ k, (m.trials x k).length ≤ 2) (ks : List ℕ) :
    let u := sweep m x ks
    u.scales ≤ ks.length ∧ u.tested ≤ u.listed ∧ u.listed ≤ u.scales * 2 := by
  induction ks with
  | nil => simp [sweep]
  | cons k ks ih =>
    have := tests_le m x k (m.trials x k)
    specialize h k
    simp only [sweep, List.length_cons]
    split
    · dsimp only; omega
    · omega

variable (B : ℕ)

/-- Follow the accepted state at each update. Include the last stopping
check even when the fuel is exactly exhausted. -/
def counts : ℕ → α → Usage
  | 0, _ => ⟨1, 0, 0, 0⟩
  | fuel+1, y =>
    if m.done y then ⟨1, 0, 0, 0⟩
    else
      let u := sweep m y (List.range' 2 (depth B - 1))
      let v : Usage := match search m B y with
        | none => ⟨0, 0, 0, 0⟩
        | some (_, _, z) => counts fuel z
      ⟨v.checks + 1, u.scales + v.scales, u.listed + v.listed, u.tested + v.tested⟩

theorem counts_bound (h : ∀ y k, (m.trials y k).length ≤ 2)
    {fuel n : ℕ} {y : α} (hr : run m B fuel x = some (n,y)) :
    let u := counts m B fuel x
    u.checks = n + 1 ∧ u.scales ≤ n * (depth B - 1) ∧
      u.tested ≤ u.listed ∧ u.listed ≤ u.scales * 2 := by
  induction fuel generalizing n x with
  | zero =>
    cases hd : m.done x <;> simp [run, hd] at hr
    simp [counts, ← hr.1]
  | succ fuel ih =>
    cases hd : m.done x with
    | true =>
      simp [run, hd] at hr
      simp [counts, hd, ← hr.1]
    | false =>
      cases hs : search m B x with
      | none => simp [run, hd, hs] at hr
      | some r =>
        obtain ⟨k,b,z⟩ := r
        simp only [run, hd, Bool.false_eq_true, ite_false, hs] at hr
        obtain ⟨⟨j,w⟩,hw,he⟩ := Option.map_eq_some_iff.mp hr
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        have hsweep := sweep_bound m x (h x) (List.range' 2 (depth B - 1))
        rw [List.length_range'] at hsweep
        have hi := ih z hw
        simp only [counts, hd, Bool.false_eq_true, ite_false, hs, Nat.succ_mul]
        omega

end MatrixDiscrepancy.StepCount
