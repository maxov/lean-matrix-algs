import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Law

/-! The finite-word experiment loses at most one more unit of the
inverse confidence parameter. No lower bound on edge weights is used. -/
namespace GraphAlgorithms.Elim.Incidence.Discrete
open RAMLib.Random
noncomputable section
variable {n m r k R : ℕ} [NeZero R] (G : Graph n m) (hr : 0 < r)

def resolution (n m r k : ℕ) := 2*k*n*(n+1+2*((m+n)*r)*((m+n)*r))
def bits (n m r k : ℕ) := 1 + Nat.clog 2 (resolution n m r k)
def alphabet (n m r k : ℕ) := 2^bits n m r k

instance : NeZero (alphabet n m r k) := ⟨(Nat.two_pow_pos _).ne'⟩

theorem enough (n m r k : ℕ) : resolution n m r k ≤ alphabet n m r k :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

theorem small_loss (hk : 0 < k) (large : resolution n m r k ≤ R) :
    n * expense (n+1) ((m+n)*r) R ≤ 1 / (k:ℝ) := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne R)
  have h : (2:ℝ)*k*n*((n+1:ℕ) + 2*((m+n)*r:ℕ)*((m+n)*r:ℕ)) ≤ R := by
    unfold resolution at large
    exact_mod_cast large
  unfold expense
  field_simp
  linarith

abbrev Words (n m r k R : ℕ) := Fin (count n m r k) → Fin R

/-- Transfer a joint event on the final store and scan cost from
exact tickets to a fixed finite buffer, including on shifted inputs. -/
theorem trial_from {s : Store (n+1)} (initial : s.draws = 0)
    (size : s.edges.length ≤ (m+n)*r) (hk : 0 < k) (large : resolution n m r k ≤ R)
    (P : Result (n+1) → Prop) (bounded : ∀ z, P z → z.1.draws ≤ drawLimit n m r k)
    {δ : ℝ} (orig : ideal leftEndpoints Fin.succ (Nat.le_succ n) s size
      (fun z => failureIndicator (P z)) ≤ δ)
    (event : Words n m r k R → Prop)
    (success : ∀ x, P (path (stream x) Fin.succ s) → event x) :
    RAMLib.Random.mean (fun x => failureIndicator (event x)) ≤ δ + 1 / (k:ℝ) := by
  let f := fun y => failureIndicator (P y)
  let l := n+1+2*((n+1)*((m+n)*r))
  have le : count n m r k ≤ l := Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (min_le_left _ _)) _
  have lower : RAMLib.Random.mean (fun x => failureIndicator (event x)) ≤
      expectation l (fun x : ℕ → Fin R => f (path x Fin.succ s)) := by
    refine truncate le _ _ ?_
    intro x
    have cap : (path (stream x) Fin.succ s).1.draws ≤ (n+1)*((m+n)*r) := by
      have h := path_cap (stream x) Fin.succ size
      rw [initial,zero_add] at h
      exact h.trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
    have imp : P (path (stream x) Fin.succ s) → event (x ∘ Fin.castLE le) := by
      intro good
      exact success _ ((compact_path x (le_min cap (bounded _ good)) le) ▸ good)
    dsimp only [f]
    unfold failureIndicator
    split_ifs <;> first | norm_num1; done | grind
  have cap : offset s + 2*(n*((m+n)*r)) ≤ l := by
    rw [offset,initial]
    unfold l
    rw [Nat.succ_mul n]; omega
  have upper := transfer (R := R) leftEndpoints (Fin.succ_injective n) (Nat.le_succ n)
    size cap f (by intro z; unfold f failureIndicator; split <;> simp)
    (by intro z; unfold f failureIndicator; split <;> simp)
  exact lower.trans (upper.trans (add_le_add orig (small_loss hk large)))

theorem trial {ε : ℝ} (he : 0 < ε) (half : ε ≤ 1/2)
    (hk : 0 < k) (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (large : resolution n m r k ≤ R)
    (event : Words n m r k R → Prop)
    (success : ∀ x, Good G r k ε (run G hr (stream x)) → event x) :
    RAMLib.Random.mean (fun x => failureIndicator (event x)) ≤ 4 / (k:ℝ) := by
  have size : (lapStart G r hr).edges.length ≤ (m+n)*r :=
    split_size (Schur.grounded G 0 (fun _ => le_rfl)) r hr
  have orig : ideal leftEndpoints Fin.succ (Nat.le_succ n) _ size
      (fun y => failureIndicator (Good G r k ε y)) ≤ 3 / (k:ℝ) :=
    lap_fast leftEndpoints G hr he half hk copies
      (fun u => Good G r k ε (lapOutcome G hr u,lapScans G hr u)) (fun _ h d s => ⟨h,d,s⟩)
  exact (trial_from rfl size hk large (Good G r k ε) (fun _ h => h.2.1) orig event success).trans_eq
    (by ring)

end
end GraphAlgorithms.Elim.Incidence.Discrete
