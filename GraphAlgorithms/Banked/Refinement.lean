import GraphAlgorithms.Banked.Graph
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace RealRAM
open Matrix
noncomputable section

/-- The algorithm owns real banks 2 (iterate), 3 (residual), 4 (correction).
The solver can use arbitrary other storage. Its prepared data must survive
the algorithm's writes. The contract requires a program only on supported graphs. -/
structure Solver where
  prepare : Extended 0
  query : Extended 0
  supports : ∀ {n m}, Graph n m → Prop
  prepTime : ∀ {n m}, Graph n m → ℕ
  queryTime : ∀ {n m}, Graph n m → ℕ
  answer : ∀ {n m}, Graph n m → Vec n → Vec n
  ready : ∀ {n m}, Graph n m → Assertion
  stable : ∀ {n m} {G : Graph n m} {s t : Memory} {a : BankId},
    ready G s → (a = 2 ∨ a = 3 ∨ a = 4) → ScalarFrame a s t → ready G t
  setup : ∀ {n m} (G : Graph n m) (b : Vec n) (k : ℕ), supports G →
    Hoare prepare (fun s => G.Stored s ∧ Holds 1 b s ∧ s.nat 0 2 = k)
      (fun s => G.Stored s ∧ Holds 1 b s ∧ s.nat 0 2 = k ∧ ready G s) (prepTime G)
  call : ∀ {n m} (G : Graph n m) (b x v : Vec n), supports G →
    Hoare query
      (fun s => G.Stored s ∧ Holds 1 b s ∧ Holds 2 x s ∧ ready G s ∧ Holds 3 (G.lap *ᵥ v) s)
      (fun s => G.Stored s ∧ Holds 1 b s ∧ Holds 2 x s ∧ ready G s ∧
        Holds 4 (answer G (G.lap *ᵥ v)) s) (queryTime G)
  contracts : ∀ {n m} (G : Graph n m), supports G → ∀ v,
    G.seminorm (answer G (G.lap *ᵥ v) - v) ≤ (1/2 : ℝ) * G.seminorm v

namespace Solver
variable (S : Solver) {n m : ℕ} (G : Graph n m)

def next (b x : Vec n) := x + S.answer G (b - G.lap *ᵥ x)

def approx (b : Vec n) : ℕ → Vec n
  | 0 => 0
  | i+1 => S.next G b (approx b i)

theorem contract_step (ok : S.supports G) (z x : Vec n) :
    G.seminorm (S.next G (G.lap *ᵥ z) x - z) ≤ (1/2 : ℝ) * G.seminorm (x-z) := by
  have symm : G.seminorm (z-x) = G.seminorm (x-z) := by
    unfold Graph.seminorm
    rw [G.energy_eq, G.energy_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  rw [next, ← mulVec_sub, show x + S.answer G (G.lap *ᵥ (z-x)) - z =
    S.answer G (G.lap *ᵥ (z-x)) - (z-x) by abel, ← symm]
  exact S.contracts G ok _

/-- Relative to *any* exact solution. No inverse, connectivity or
strict positivity assumption, and no division by a possibly zero norm. -/
theorem error (ok : S.supports G) (z : Vec n) (k : ℕ) :
    G.seminorm (S.approx G (G.lap *ᵥ z) k - z) ≤ (1/2 : ℝ)^k * G.seminorm z := by
  induction k with
  | zero =>
    rw [approx, zero_sub, pow_zero, one_mul]
    have eq : G.energy (-z) = G.energy z := by
      rw [G.energy_eq, G.energy_eq]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.neg_apply]
      ring
    simp [Graph.seminorm, eq]
  | succ k ih =>
    rw [approx, pow_succ', mul_assoc]
    exact (S.contract_step G ok z _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

def body := Graph.applyLap 2 3 ;; zipVec .sub 1 3 3 ;; S.query ;; zipVec .add 2 4 2

def invariant (b x : Vec n) : Assertion :=
  fun s => G.Stored s ∧ Holds 1 b s ∧ Holds 2 x s ∧ S.ready G s

def stepTime := Graph.lapTime n m + ((3 + n * 10) + (S.queryTime G + (3 + n * 10)))

/-- The residual overwrites Lx. Updating x also uses an in-place operation. -/
theorem body_spec (ok : S.supports G) (z x : Vec n) :
    Hoare S.body (S.invariant G (G.lap *ᵥ z) x)
      (S.invariant G (G.lap *ᵥ z) (S.next G (G.lap *ᵥ z) x)) (S.stepTime G) := by
  apply liftHoare
  rintro s ⟨g, b, hx, r⟩
  apply (Graph.lap_spec (out := 3) g (by decide) (by decide) hx).bind
  rintro t ⟨ft, lap⟩
  have gt := g.keep ft (by decide)
  have bt := ft.keep (by decide) b
  have xt := ft.keep (by decide) hx
  have rt := S.stable r (by simp) ft
  apply (sub_spec t 1 3 3 _ _ gt.vertices bt lap).bind
  rintro u ⟨fu, residual⟩
  rw [← mulVec_sub] at residual
  have qu := S.call G (G.lap *ᵥ z) x (z-x) ok
  have start := qu.weaken (P' := (· = u)) (fun _ he => by
    subst_vars
    exact ⟨gt.keep fu (by decide), fu.keep (by decide) bt, fu.keep (by decide) xt,
      S.stable rt (by simp) fu, residual⟩) (Q' := _) (fun _ h => h) le_rfl
  apply start.bind
  rintro v ⟨gv, bv, xv, rv, corr⟩
  rw [mulVec_sub] at corr
  apply (add_spec v 2 4 2 _ _ gv.vertices xv corr).post
  rintro w ⟨fw, xw⟩
  exact ⟨gv.keep fw (by decide), fw.keep (by decide) bv, xw, S.stable rv (by simp) fw⟩

def program := S.prepare ;; zeros (header 0) 2 ;; Code.times (header 2) S.body

def totalTime (k : ℕ) :=
  S.prepTime G + ((3 + n * 5) + (3 + k * (S.stepTime G + 2)))

/-- The same program is used for all dimensions and iteration counts. -/
theorem program_spec (ok : S.supports G) (z : Vec n) (k : ℕ) :
    Hoare S.program (fun s => G.Stored s ∧ Holds 1 (G.lap *ᵥ z) s ∧ s.nat 0 2 = k)
      (S.invariant G (G.lap *ᵥ z) (S.approx G (G.lap *ᵥ z) k)) (S.totalTime G k) := by
  apply (S.setup G (G.lap *ᵥ z) k ok).bind
  rintro s ⟨g, b, count, r⟩
  apply (zeros_spec s (header 0) 2 g.vertices).bind
  rintro t ⟨f, zero⟩
  apply Hoare.times (header 2) k
    (fun i => S.invariant G (G.lap *ᵥ z) (S.approx G (G.lap *ᵥ z) i)) (S.stepTime G)
  · rintro u hu; subst u
    exact ⟨show t.nat 0 2 = k by rw [f.nat, count], g.keep f (by decide),
      f.keep (by decide) b, zero, S.stable r (by simp) f⟩
  · intro i _
    rw [approx]
    exact S.body_spec G ok z _

/-- A relational postcondition combining the machine and convergence proofs. -/
theorem refinement (ok : S.supports G) (b z : Vec n) (consistent : G.lap *ᵥ z = b) (k : ℕ) :
    Hoare S.program (fun s => G.Stored s ∧ Holds 1 b s ∧ s.nat 0 2 = k)
      (fun t => ∃ x, Holds 2 x t ∧ G.seminorm (x-z) ≤ (1/2 : ℝ)^k * G.seminorm z)
      (S.totalTime G k) := by
  subst b
  exact (S.program_spec G ok z k).post fun _ h => ⟨_, h.2.2.1, S.error G ok z k⟩

theorem runtime (k : ℕ) :
    S.totalTime G k ≤ S.prepTime G + 6 + 5*n + 40 * (k * (S.queryTime G + m + n + 1)) := by
  have h : S.stepTime G + 2 ≤ 40 * (S.queryTime G + m + n + 1) := by
    unfold stepTime Graph.lapTime
    omega
  unfold totalTime
  have hk := Nat.mul_le_mul_left k h
  rw [← mul_assoc, mul_comm k 40, mul_assoc] at hk
  omega

end Solver
end
end RealRAM
