module

public import Algorithms.Solvers.Ellipsoid.Theory.Objective
public import Algorithms.Solvers.Ellipsoid.Theory.Contracts
import Mathlib.Tactic.Linarith

/-! Weak optimization from weak separation without a positive inradius.
An oracle error of δ consumes 2δ of geometric slack. The remaining
radius can be used for the objective cut. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d b : ℕ} {p : Fin d → ℚ} {oracle : Oracle d} {K : (Fin d → ℝ) → Prop}
    {δ ε ρ P : ℝ} {R : ℚ}

theorem WeakSeparation.central (sep : WeakSeparation oracle K δ) (dp : 0 ≤ δ) :
    Separates oracle (Inner K (2*δ)) := by
  intro c a reply x inside
  have h := sep c
  rw [reply] at h
  obtain ⟨⟨_,i,hi⟩,cut⟩ := h
  refine ⟨fun hz => by simp [hz] at hi,?_⟩
  let w : Fin d → ℝ := Pi.single i (embed a i)
  have ai : embed a i * embed a i = 1 := by
    have abs : |embed a i| = 1 := by simpa [embed] using congrArg (Rat.cast (K := ℝ)) hi
    rw [←sq,←sq_abs,abs,one_pow]
  have norm : w ⬝ᵥ w = 1 := by
    unfold w
    rw [dotProduct_single,Pi.single_eq_same,ai]
  have lift : embed a ⬝ᵥ w = 1 := by
    unfold w
    rw [dotProduct_single,ai]
  have hm : Inner K δ (x+δ • w) := by
    apply inside.shift dp dp (by linarith)
    rw [add_sub_cancel_left,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,norm,mul_one,sq]
  have le := cut _ hm
  rw [add_sub_right_comm,dotProduct_add,dotProduct_smul,smul_eq_mul,lift,mul_one] at le
  linarith

/-- Maximization with weak feasibility and comparison on the ε-inner
region. No convexity or nonemptiness hypothesis is required. -/
theorem optimize_weak (hd : 0 < d) (pos : 0 < R) (rp : 0 < ρ)
    (scale : (R:ℝ) ≤ 2^b * ρ) (outer : OuterBound K R)
    (sep : WeakSeparation oracle K δ) (dp : 0 ≤ δ) (reserve : 2*δ+ρ ≤ ε)
    (pp : 0 ≤ P) (objective : embed p ⬝ᵥ embed p ≤ P^2) (loss : P*ρ ≤ ε) :
    WeakMaximum K ε p (optimize oracle p R (iterations d b)) := by
  have find (x : Fin d → ℝ) (hx : Inner K ε x) :
      ∃ c, optimize oracle p R (iterations d b) = some c ∧
        embed p ⬝ᵥ x - ε ≤ embed p ⬝ᵥ embed c := by
    apply optimize_robust hd pos rp scale (sep.central dp) p (v := x)
    intro z hz
    have inner := hx.shift (by linarith : 0 ≤ 2*δ) rp.le reserve hz
    refine ⟨inner,outer z inner.mem,?_⟩
    have le := (abs_le.mp (dot_bound pp rp.le objective hz)).1
    rw [dotProduct_sub] at le
    linarith
  unfold WeakMaximum
  cases run : optimize oracle p R (iterations d b) with
  | none =>
    intro x hx
    obtain ⟨_,hit,_⟩ := find x hx
    rw [run] at hit
    contradiction
  | some z =>
    have ok := sep z
    rw [optimize_sound run] at ok
    refine ⟨Near.enlarge ok dp (by linarith),fun x hx => ?_⟩
    obtain ⟨c,hit,le⟩ := find x hx
    rw [run] at hit
    cases hit
    linarith

end MatrixAlgorithms.Ellipsoid
