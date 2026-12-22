import Algorithms.Laplacian.Factor.Storage.Cost

/-! Bounds for the assembled program. The ticket distribution is the exact
finite quadrature of Incidence.trial. Reading the real tickets is charged,
and generating them is outside the supplied-tape algorithm. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open MatrixAlgorithms.SparseFactor
variable {n m r k w : ℕ} (B : Bins)
  (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)

def expectedTime (n m r : ℕ) : ℝ :=
  fixed n m r + ((rate ((m+n)*r) : ℝ) + 109) *
    (2 * (m+n : ℕ) * (r:ℝ) * (1 + Nat.clog 2 n))

theorem expected_budget :
    Elim.run (Elim.active n) (Elim.setup G d pos r hr)
      (fun z => (budget n m r z : ℝ)) ≤ expectedTime n m r := by
  let f := fun z : Store (n+1) => (z.draws : ℝ)
  refine (run_mono (g := fun z => (fixed n m r : ℝ) +
      ((rate ((m+n)*r) : ℝ) + 109) * f z) ?_).trans ?_
  · intro z path
    dsimp [f]
    exact_mod_cast budget_le path
  have e := (expected_setup (Schur.grounded G d (fun i => (pos i).le)) r hr (Elim.active n)).1
  rw [active_card] at e
  rw [affine]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e (by positivity))

theorem execute (b : Request) (hw : Cslib.WordRAM.logWidth 12 (extent b) ≤ w) :
    ∃ y j, solution b y ∧ ExecutesSlice (M := real) w (builder.program 7)
      (.initList (.inl 0) (enc.encode b)) (resultEnc.encode y) j ∧ j ≤ priceOn b+1 := by
  obtain ⟨y,ok,spec⟩ := computes b trivial
  have ready := width b.toProblem b.r ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 12)).trans hw)
  obtain ⟨_,⟨_,le,run⟩,out,_⟩ := spec w _ ⟨rfl,ready⟩
  have pc : builder.size < 2^12 := by decide
  exact ⟨_,_,ok,out.halt run (pc.trans_le
    (Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_right 12 (Nat.succ_pos _)).trans hw))),
    Nat.add_le_add_right le 1⟩

variable (b : Vec n) (p : ℕ)

def request (u : Supply (n+1) ((m+n)*r)) : Request :=
  ⟨⟨⟨⟨n,m,G,d⟩,b⟩,p⟩,r,pos,hr,u⟩

/-- Expected *executed* instruction count and the probability of reaching a cap,
for any initial width large enough for the input and scratch. -/
theorem measured (hw : Cslib.WordRAM.logWidth 12 (volume n m r) ≤ w) :
    ∃ steps : Supply (n+1) ((m+n)*r) → ℕ,
      (∀ u, let x := request G d pos hr b p u
        ∃ y, solution x y ∧ ExecutesSlice (M := real) w (builder.program 7)
          (.initList (.inl 0) (enc.encode x)) (resultEnc.encode y) (steps u)) ∧
      trial B G d pos hr (fun u => (steps u : ℝ)) ≤ expectedTime n m r+1 ∧
      ∀ limit : ℝ, 0 < limit → trial B G d pos hr (fun u =>
        if limit ≤ (steps u : ℝ) then (1:ℝ) else 0) ≤ (expectedTime n m r+1)/limit := by
  choose y steps ok run cost using fun u => execute (request G d pos hr b p u) hw
  have bound (u) : (steps u : ℝ) ≤ 1+(budget n m r (outcome G d pos hr u) : ℝ) := by
    rw [add_comm]; exact_mod_cast cost u
  let f := fun z : Store (n+1) => 1+(budget n m r z : ℝ)
  have avg : Elim.run (Elim.active n) (Elim.setup G d pos r hr) f ≤ expectedTime n m r+1 := by
    have eq := affine (Elim.active n) (Elim.setup G d pos r hr) 1 1
      (fun z => (budget n m r z : ℝ))
    simp only [one_mul] at eq
    rw [show Elim.run _ _ f = _ from eq,add_comm]
    exact add_le_add_left (expected_budget G d pos hr) 1
  refine ⟨steps,fun u => ⟨y u,ok u,run u⟩,
    (average_le B (Fin.succ_injective n) _ _ _ f bound).trans avg,?_⟩
  intro limit hl
  let g := fun z => if limit ≤ f z then (1:ℝ) else 0
  refine (average_le B (Fin.succ_injective n) _ _ _ g ?_).trans ?_
  · intro u
    split
    · rename_i h
      exact le_of_eq (ite_eq_left (h.trans (bound u))).symm
    unfold g
    split <;> norm_num
  rw [le_div_iff₀ hl,mul_comm]
  have eq := affine (Elim.active n) (Elim.setup G d pos r hr) 0 limit g
  rw [zero_add] at eq
  change limit * Elim.run (Elim.active n) (Elim.setup G d pos r hr) g ≤ _
  rw [← eq]
  refine (run_mono ?_).trans avg
  intro z _
  unfold g
  split
  · simpa using ‹limit ≤ f z›
  simp only [mul_zero,zero_add]
  unfold f
  positivity

end
end GraphAlgorithms.Elim.Incidence.Machine
