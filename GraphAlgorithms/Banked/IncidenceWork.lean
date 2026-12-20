import GraphAlgorithms.Banked.IncidenceBuilder

/-! Bound the complete construction, including all memory traffic for
stale rows, the projected factor, and preparation of sampler inputs. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset
variable {n m r : ℕ} (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)

def fixed (n m r : ℕ) :=
  initTime n m r + 9 + 84*((m+n)*r) + n*poolFee n + 76*n

def expectedTime (n m r : ℕ) : ℝ :=
  fixed n m r + ((rate ((m+n)*r) : ℝ) + 245) *
    (2 * (m+n : ℕ) * (r:ℝ) * (1 + Nat.clog 2 n))

theorem budget_le {z : Store (n+1)} (path : Path (Elim.active n) (Elim.setup G d pos r hr) z) :
    budget n m r z ≤ fixed n m r + (rate ((m+n)*r) + 245) * z.draws := by
  have h := path.budget _ (split_size (GraphAlgorithms.Schur.grounded G d (fun i => (pos i).le)) r hr)
  simp only [Elim.setup,initial,zero_add,zero_mul,add_zero,active_card] at h
  have := pool_bound n
  unfold budget loopTime credit fixed
  rw [Nat.add_mul (rate _) 245,Nat.mul_comm (rate _)]
  omega

theorem expected_budget :
    Elim.run (Elim.active n) (Elim.setup G d pos r hr)
      (fun z => (budget n m r z : ℝ)) ≤ expectedTime n m r := by
  let f := fun z : Store (n+1) => (z.draws : ℝ)
  refine (run_mono (g := fun z => (fixed n m r : ℝ) +
      ((rate ((m+n)*r) : ℝ) + 245) * f z) ?_).trans ?_
  · intro z path
    dsimp [f]
    exact_mod_cast budget_le G d pos hr path
  have e := (expected_setup (GraphAlgorithms.Schur.grounded G d (fun i => (pos i).le)) r hr (Elim.active n)).1
  rw [active_card] at e
  rw [affine]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e (by positivity))

theorem budget_cap (limit : ℝ) (hl : 0 < limit) :
    Elim.run (Elim.active n) (Elim.setup G d pos r hr)
      (fun z => if limit ≤ (budget n m r z : ℝ) then (1:ℝ) else 0) ≤
        expectedTime n m r / limit := by
  rw [le_div_iff₀ hl,mul_comm]
  have eq := affine (Elim.active n) (Elim.setup G d pos r hr) 0 limit
    (fun z => if limit ≤ (budget n m r z : ℝ) then (1:ℝ) else 0)
  rw [zero_add] at eq
  rw [← eq]
  refine (run_mono ?_).trans (expected_budget G d pos hr)
  intro z _
  split
  · simpa using ‹limit ≤ (budget n m r z : ℝ)›
  simp

end
end GraphAlgorithms.Elim.Incidence
