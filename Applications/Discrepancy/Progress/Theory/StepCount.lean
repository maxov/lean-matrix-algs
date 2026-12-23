import Applications.Discrepancy.Signing.Theory.Base
import Mathlib.Tactic.FieldSimp

/-!
# Quantitative progress of the halving loop

This is a conditional algorithmic theorem. The state type contains feasible states.
A trial generator lists the feasible candidates for the current branch and scale.
The generator, potential, stopping test and Boolean test of sufficient decrease
are parameters. The proof requires local estimates for the true rounded trials.
It does not assume that any test passes or that the search terminates.

The code searches scales in decreasing step-size order, with a worst-case cap
on the number of scales. The cap is proved sufficient. The theorem counts
accepted updates and bounds the halving exponent, without costing oracle calls.
-/
namespace MatrixDiscrepancy.StepCount
universe u

noncomputable def step (k : ℕ) : ℝ := 1 / (2:ℝ)^k

/-- First exponent with dyadic step at most B⁻³². -/
def depth (B : ℕ) : ℕ := Nat.clog 2 (B^32)

theorem depth_le (B : ℕ) : depth B ≤ 32 * Nat.clog 2 B := by
  rw [depth, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) B) 32

theorem dyadic_bounds {B : ℕ} (hB : 18 ≤ B) :
    2 ≤ depth B ∧ step (depth B) ≤ 1 / (B:ℝ)^32 ∧
    ∀ k ≤ depth B, 1 / (2 * (B:ℝ)^32) ≤ step k := by
  have hb : 0 < B := by omega
  have hb32 : 2 < B^32 :=
    lt_of_lt_of_le (by omega : 2 < B) (by simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 32))
  have hd : 2 ≤ depth B := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hb32
  refine ⟨hd, one_div_le_one_div_of_le (by positivity) ?_, ?_⟩
  · exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (B^32)
  · intro k hk
    have hr : 2 ^ (depth B).pred < B^32 :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have h2 : 2 ^ k ≤ 2 * B^32 := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans ?_
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos (show 0 < depth B by omega), pow_succ']
      exact Nat.mul_le_mul_left 2 hr.le
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast h2

theorem step_pos (k : ℕ) : 0 < step k := by unfold step; positivity

/-- The chosen cutoff lies inside half the common analytic radius. -/
theorem inside_radius {B : ℝ} (hB : 18 ≤ B) :
    1 / B^32 ≤ 1 / (2 * B^9) := by
  have hb : 1 ≤ B := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ B * B^9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = B^10 := by ring
    _ ≤ B^32 := pow_le_pow_right₀ hb (by decide)

/-- The quadratic gain dominates the cubic error, including rounding. -/
theorem gain {B η : ℝ} (hB : 18 ≤ B) (hp : 0 < η) (hs : η ≤ 1 / B^32) :
    η^2 / (500 * B) < η^2 / (96 * B) - 4 * B^28 * η^3 := by
  have hb : 0 < B := by linarith
  have hc : (768:ℝ) ≤ B^3 := by
    exact le_trans (by norm_num : (768:ℝ) ≤ 18^3) (pow_le_pow_left₀ (by norm_num) hB _)
  have ht : 4 * B^28 * η ≤ 1 / (192 * B) := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * B^28)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = 768 * B^29 := by ring
      _ ≤ B^3 * B^29 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 * B^32 := by ring
  have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg η)
  calc
    _ < η^2 / (192 * B) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = η^2 / (96 * B) - 1 / (192 * B) * η^2 := by ring
    _ ≤ _ := sub_le_sub_left (by convert ht' using 1; ring) _

theorem freeze_error {B η : ℝ} (hB : 18 ≤ B) (hs : η ≤ 1 / B^32) :
    4 * B^10 * η < 1 := by
  have hb : 1 ≤ B := by linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * B^10)) ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_one, one_mul]
  calc
    _ < B * B^10 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = B^11 := by ring
    _ ≤ B^32 := pow_le_pow_right₀ hb (by decide)

theorem unit_gain {B η : ℝ} (hB : 18 ≤ B) (hη : 1 / (2 * B^32) ≤ η) :
    1 / (2000 * B^65) ≤ η^2 / (500 * B) := by
  have hb : 0 < B := by linarith
  calc
    _ = (1 / (2 * B^32))^2 / (500 * B) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hη 2) (by positivity)

/-- The Boolean tag is true on a freeze and false on a rounded movement.
The order of the list is the deterministic tie-breaking order. -/
structure Machine (α : Type u) where
  potential : α → ℝ
  done : α → Bool
  trials : α → ℕ → List (Bool × α)
  test : α → ℕ → Bool × α → Bool

variable {α : Type u} (m : Machine α) (B : ℕ)

/-- A local alternative valid for the small steps of the analysis.
The first branch compares with the auxiliary margin after losing at least
eight units by deletion. The second averages the two rounded orientations. -/
def Estimates (x : α) (k : ℕ) : Prop :=
  (∃ y, (true, y) ∈ m.trials x k ∧
    m.potential y ≤ m.potential x + 4 * (B:ℝ)^10 * step k - 8) ∨
  (∃ y z, (false, y) ∈ m.trials x k ∧ (false, z) ∈ m.trials x k ∧
    step k ^ 2 / (96 * (B:ℝ)) - 4 * (B:ℝ)^28 * step k ^ 3 ≤
      m.potential x - (m.potential y + m.potential z) / 2)

/-- The analytic and feasibility inputs to the search theorem. An exact
acceptance comparison is required on listed candidates only. -/
structure Valid : Prop where
  large : 18 ≤ B
  nonneg : ∀ x, 0 ≤ m.potential x
  exact_test : ∀ x k t, t ∈ m.trials x k → (m.test x k t = true ↔
    (if t.1 then 1 else step k ^ 2 / (500 * (B:ℝ))) ≤ m.potential x - m.potential t.2)
  local_estimates : ∀ x, m.done x = false → m.potential x ≤ B →
    ∀ k, 2 ≤ k → step k ≤ 1 / (2 * (B:ℝ)^9) → Estimates m B x k

/-- The first successful candidate at a fixed scale. -/
def attempt (x : α) (k : ℕ) : Option (ℕ × Bool × α) :=
  ((m.trials x k).find? (m.test x k)).map (fun t => (k,t))

/-- Try k = 2,3,...,depth B, stopping at the first successful scale. -/
def search (x : α) : Option (ℕ × Bool × α) :=
  (List.range' 2 (depth B - 1)).findSome? (attempt m x)

variable {m B} {x : α}

theorem pass_at_cutoff (v : Valid m B) (hd : m.done x = false)
    (hx : m.potential x ≤ B) {k : ℕ} (hk : 2 ≤ k) (hs : step k ≤ 1 / (B:ℝ)^32) :
    ∃ t ∈ m.trials x k, m.test x k t = true := by
  have hB : (18 : ℝ) ≤ B := by exact_mod_cast v.large
  rcases v.local_estimates x hd hx k hk (hs.trans (inside_radius hB)) with
    ⟨y, hy, hm⟩ | ⟨y, z, hy, hz, hm⟩
  · refine ⟨_, hy, (v.exact_test _ _ _ hy).mpr ?_⟩
    change 1 ≤ m.potential x - m.potential y
    linarith only [hm, freeze_error hB hs]
  · have ht := (gain hB (step_pos k) hs).trans_le hm
    by_cases h : step k ^ 2 / (500 * (B:ℝ)) ≤ m.potential x - m.potential y
    · exact ⟨_, hy, (v.exact_test _ _ _ hy).mpr h⟩
    · refine ⟨_, hz, (v.exact_test _ _ _ hz).mpr ?_⟩
      change step k ^ 2 / (500 * (B:ℝ)) ≤ m.potential x - m.potential z
      linarith only [h, ht]

private lemma none_of_findSome {a : Type} {b : Type u} {l : List a} {f : a → Option b}
    (h : l.findSome? f = none) : ∀ i ∈ l, f i = none := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.findSome?_cons] at h
    cases ht : f i with
    | none => simp [ht]; exact ih (by simpa [ht] using h)
    | some u => simp [ht] at h

private theorem search_succeeds (v : Valid m B) (hd : m.done x = false)
    (hx : m.potential x ≤ B) : search m B x ≠ none := by
  obtain ⟨h2, hc, _⟩ := dyadic_bounds v.large
  obtain ⟨t, ht, hp⟩ := pass_at_cutoff v hd hx h2 hc
  have hk : depth B ∈ List.range' 2 (depth B - 1) := by
    rw [List.mem_range']
    exact ⟨depth B - 2, by omega, by omega⟩
  intro hn
  have he := none_of_findSome (f := attempt m x) hn _ hk
  unfold attempt at he
  rw [Option.map_eq_none_iff, List.find?_eq_none] at he
  exact he _ ht hp

/-- A successful finite search with a uniform lower bound on the step
size and on the drop, even when the first successful trial is a freeze. -/
theorem search_progress (v : Valid m B) (hd : m.done x = false)
    (hx : m.potential x ≤ B) :
    ∃ k t, search m B x = some (k,t) ∧ 2 ≤ k ∧ k ≤ depth B ∧
      t ∈ m.trials x k ∧ m.test x k t = true ∧
      1 / (2 * (B:ℝ)^32) ≤ step k ∧
      1 / (2000 * (B:ℝ)^65) ≤ m.potential x - m.potential t.2 := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (search_succeeds v hd hx)
  obtain ⟨l, k, l', hlist, he, _⟩ := List.findSome?_eq_some_iff.mp hr
  have hmem : k ∈ List.range' 2 (depth B - 1) := by rw [hlist]; simp
  obtain ⟨i, hi, heq⟩ := List.mem_range'.mp hmem
  have hk : k ≤ depth B := by omega
  unfold attempt at he
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp he
  have mem := List.mem_of_find?_eq_some ht
  have pass := List.find?_some ht
  have hstep := (dyadic_bounds v.large).2.2 k hk
  refine ⟨k, t, hr, by omega, hk, mem, pass, hstep, ?_⟩
  refine le_trans ?_ ((v.exact_test x k t mem).mp pass)
  have hB : (18 : ℝ) ≤ B := by exact_mod_cast v.large
  split
  · have hb : (1 : ℝ) ≤ (B:ℝ) ^ 65 := one_le_pow₀ (by linarith)
    rw [div_le_iff₀ (by positivity)]
    linarith
  · exact unit_gain hB hstep

/-- A finite implementation. Failure is reported on an exhausted fuel budget
or unsuccessful search. The success value records the number of accepted
updates and the terminal state. -/
def run (m : Machine α) (B : ℕ) : ℕ → α → Option (ℕ × α)
  | 0, x => if m.done x then some (0,x) else none
  | fuel+1, x =>
    if m.done x then some (0,x)
    else match search m B x with
      | none => none
      | some (_,_,y) => (run m B fuel y).map (fun r => (r.1+1, r.2))

/-- The scaled potential decreases by at least one at every accepted update. -/
theorem advance (v : Valid m B) (hd : m.done x = false) (hx : m.potential x ≤ B) :
    ∃ k b y, search m B x = some (k,b,y) ∧ m.potential y ≤ B ∧
      m.potential y * (2000 * (B:ℝ)^65) + 1 ≤ m.potential x * (2000 * (B:ℝ)^65) := by
  obtain ⟨k, ⟨b,y⟩, hs, _, _, _, _, _, gain⟩ := search_progress v hd hx
  change 1 / (2000 * (B:ℝ)^65) ≤ m.potential x - m.potential y at gain
  have hb : 0 < B := lt_of_lt_of_le (by decide) v.large
  have hpos : 0 < 2000 * (B:ℝ)^65 := by positivity
  refine ⟨k, b, y, hs, ?_, ?_⟩
  · have hle := (div_pos zero_lt_one hpos).le.trans gain
    exact (sub_nonneg.mp hle).trans hx
  · rw [div_le_iff₀ hpos, sub_mul] at gain
    exact le_sub_iff_add_le'.mp gain

theorem run_ok (v : Valid m B) (hx : m.potential x ≤ B) {fuel : ℕ}
    (hf : m.potential x * (2000 * (B:ℝ)^65) ≤ fuel) :
    ∃ n y, run m B fuel x = some (n,y) ∧ n ≤ fuel ∧ m.done y = true ∧ m.potential y ≤ B := by
  induction fuel generalizing x with
  | zero =>
    cases hd : m.done x with
    | true => exact ⟨0, x, by simp [run, hd], le_rfl, hd, hx⟩
    | false =>
      obtain ⟨k, b, y, _, _, h⟩ := advance v hd hx
      have hn := mul_nonneg (v.nonneg y) (by positivity : (0:ℝ) ≤ 2000 * (B:ℝ)^65)
      rw [Nat.cast_zero] at hf
      linarith only [hf, h, hn]
  | succ fuel ih =>
    cases hd : m.done x with
    | true => exact ⟨0, x, by simp [run, hd], Nat.zero_le _, hd, hx⟩
    | false =>
      obtain ⟨k, b, y, hs, hy, h⟩ := advance v hd hx
      rw [Nat.cast_succ] at hf
      obtain ⟨n, z, hz, hle, hdone, hval⟩ := ih hy (le_of_add_le_add_right (h.trans hf))
      exact ⟨n+1, z, by simp [run, hd, hs, hz], Nat.succ_le_succ hle, hdone, hval⟩

/-- For every initial feasible state of value at most B the bounded
implementation actually returns a terminal state within 2000 B^66 updates. -/
theorem terminates (v : Valid m B) (hx : m.potential x ≤ B) :
    ∃ n y, run m B (2000 * B^66) x = some (n,y) ∧
      n ≤ 2000 * B^66 ∧ m.done y = true ∧ m.potential y ≤ B := by
  apply run_ok v hx
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 2000 * (B:ℝ)^65)).trans ?_
  push_cast
  exact le_of_eq (by ring)

/-- Link the first-order Taylor tail of an auxiliary comparison model to
the freeze option. Here C is the auxiliary potential before deleting i. -/
theorem estimates_of_freeze {k : ℕ} {y : α} (hy : (true, y) ∈ m.trials x k)
    (C : ℝ) (hremove : m.potential y ≤ C - 8)
    (htail : |C - m.potential x| ≤ 4 * (B:ℝ) * (step k / (1 / (B:ℝ)^9))) :
    Estimates m B x k := by
  have ht := (le_abs_self _).trans htail
  simp only [one_div, div_inv_eq_mul] at ht
  refine Or.inl ⟨y, hy, ?_⟩
  linarith only [ht, hremove]

/-- The model values dominate the actual rounded trial values. Their first
derivatives cancel, and their two individual cubic errors may be unrelated.
The remainder bounds have the form supplied by the scalar Cauchy lemma. -/
theorem estimates_of_pair {k : ℕ} {y z : α}
    (hy : (false, y) ∈ m.trials x k) (hz : (false, z) ∈ m.trials x k)
    (f g : ℝ → ℝ) (hf : m.potential y ≤ f (step k)) (hg : m.potential z ≤ g (step k))
    (hf0 : f 0 = m.potential x) (hg0 : g 0 = m.potential x)
    (hlin : deriv f 0 + deriv g 0 = 0)
    (hcf : deriv (deriv f) 0 ≤ -(1 / (48 * (B:ℝ))))
    (hcg : deriv (deriv g) 0 ≤ -(1 / (48 * (B:ℝ))))
    (htf : |f (step k) - (f 0 + step k * deriv f 0 +
        step k ^ 2 * deriv (deriv f) 0 / 2)| ≤ 4 * (B:ℝ) * (step k / (1 / (B:ℝ)^9))^3)
    (htg : |g (step k) - (g 0 + step k * deriv g 0 +
        step k ^ 2 * deriv (deriv g) 0 / 2)| ≤ 4 * (B:ℝ) * (step k / (1 / (B:ℝ)^9))^3) :
    Estimates m B x k := by
  refine Or.inr ⟨y, z, hy, hz, ?_⟩
  have ht := add_le_add ((le_abs_self _).trans htf) ((le_abs_self _).trans htg)
  simp only [hf0, hg0, one_div, div_inv_eq_mul] at ht
  have h1 := congrArg (step k * ·) hlin
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hcf hcg) (sq_nonneg (step k))
  have hr : step k^2 / (96 * (B:ℝ)) = step k^2 * (1 / (48 * (B:ℝ))) / 2 := by ring
  rw [hr]
  linarith only [h1, h2, ht, hf, hg]

end MatrixDiscrepancy.StepCount
