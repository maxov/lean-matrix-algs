import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Law

/-! The joint law of the final store and the scan count. Marginalizing
the scan count recovers the original random elimination process. -/
namespace GraphAlgorithms.Elim.Incidence
noncomputable section

variable {n m r k : ℕ} (G : Graph n m) (hr : 0 < r)

def joint (f : Discrete.Result (n+1) → ℝ) :=
  lapTrial leftEndpoints G hr (fun t => f (lapOutcome G hr t,lapScans G hr t))

theorem joint_store (f : Store (n+1) → ℝ) :
    joint G hr (fun z => f z.1) = Elim.run (active n) (lapStart G r hr) f :=
  lap_law leftEndpoints G hr f

@[simp] theorem joint_const (c : ℝ) : joint G hr (fun _ => c) = c :=
  (joint_store G hr (fun _ => c)).trans (run_const ..)

theorem joint_add (f g : Discrete.Result (n+1) → ℝ) :
    joint G hr (fun z => f z + g z) = joint G hr f + joint G hr g := by
  unfold joint lapTrial
  rw [average_add]

theorem joint_complement (f : Discrete.Result (n+1) → ℝ) :
    joint G hr (fun z => 1-f z) = 1-joint G hr f := by
  rw [eq_sub_iff_add_eq,← joint_add]
  simp

theorem joint_mono {f g : Discrete.Result (n+1) → ℝ} (h : ∀ z, f z ≤ g z) :
    joint G hr f ≤ joint G hr g := by
  unfold joint lapTrial
  exact average_mono _ _ _ (fun _ => h _)

def meanBound (n m r : ℕ) := 2*(m+n)*r*(1+Nat.clog 2 n)

theorem joint_mean {f : Discrete.Result (n+1) → ℝ} {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (cost : ∀ z, f z ≤ a + b*z.1.draws + c*z.2) :
    joint G hr f ≤ a + (b+c)*meanBound n m r := by
  unfold meanBound
  push_cast
  simpa only [Nat.cast_add,joint] using lap_scan_mean leftEndpoints G hr
    (f := fun t => f (lapOutcome G hr t,lapScans G hr t)) hb hc (a := a) (fun t => cost _)

theorem mean_draws : joint G hr (fun z => ↑z.1.draws) ≤ meanBound n m r := by
  simpa using joint_mean G hr (f := fun z => ↑z.1.draws) (a := 0)
    (b := 1) (c := 0) zero_le_one le_rfl (by simp)

structure Accuracy (n r k : ℕ) (η : ℝ) : Prop where
  pos : 0 < η
  half : η ≤ 1/2
  confidence : 0 < k
  split : 16*(4*(levels n k:ℝ)/η)^2 ≤ r

variable {η : ℝ}

theorem joint_good (h : Accuracy n r k η) :
    joint G hr (fun z => failureIndicator (Discrete.Good G r k η z)) ≤ 3/(k:ℝ) :=
  lap_fast leftEndpoints G hr h.pos h.half h.confidence h.split
    (fun t => Discrete.Good G r k η (lapOutcome G hr t,lapScans G hr t))
    (fun _ a b c => ⟨a,b,c⟩)

theorem joint_spectral (h : Accuracy n r k η) :
    joint G hr (fun z => failureIndicator (Spectral G η z.1)) ≤ 1/(k:ℝ) :=
  lap_factor_failure leftEndpoints G hr h.pos h.half h.confidence h.split
    (fun t => Spectral G η (lapOutcome G hr t)) (fun _ p => p)

end
end GraphAlgorithms.Elim.Incidence
