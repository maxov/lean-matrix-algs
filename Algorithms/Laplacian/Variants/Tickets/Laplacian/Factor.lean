import Algorithms.Laplacian.Variants.Tickets.Laplacian.Input
import Algorithms.Laplacian.Factor.Storage.Measured
import Algorithms.Laplacian.Solve.Theory.Singular

/-! The stored diagonal includes the factor of two for damped refinement.
Dividing it by two recovers the diagonal of the spectral approximant. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Laplacian
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m r k w : ℕ} (G : Graph n m) {ε : ℝ} {z : Store (n+1)} {F : Raw n n}

def Approximates (ε : ℝ) (F : Raw n n) : Prop :=
  ∀ x, let e := G.energy (MatrixAlgorithms.SparseFactor.run (transposed F.ops) x)
       (1-ε)*e ≤ diagEnergy F.pivot x / 2 ∧ diagEnergy F.pivot x / 2 ≤ (1+ε)*e

theorem factor_approx (h : Represents z F) (ok : Spectral G ε z) : Approximates G ε F := by
  intro x
  have eq : diagEnergy F.pivot x = 2 * diagEnergy (fun i => z.diag i.succ) x := by
    simp only [diagEnergy,h.pivot,Finset.mul_sum,mul_assoc]
  dsimp only
  rw [eq,transpose_action h.action]
  have lo := abs_le.mp (ok x)
  constructor <;> linarith only [lo.1,lo.2]

theorem compatible (ok : Approximates G (1/2) F) : Compatible F.ops F.pivot G.lap := by
  apply G.compatible_of_bounds
  intro x
  obtain ⟨lo,hi⟩ := ok x
  dsimp only
  constructor <;> linarith only [lo,hi]

def factorProgram : Block := .seq prepare builder

variable (hr : 0 < r) (u : LapTape n m r)

def factorTime (n m r : ℕ) (z : Store (n+1)) := prepTime n + budget n m r z + 1

def Built (u : LapTape n m r) (w j : ℕ) (F : Raw n n) : Prop :=
  ExecutesSlice (M := real) w (factorProgram.program 7)
    (.initList (.inl 0) (input G 0 0 u)) (resultEnc.encode ⟨n,F⟩) j

theorem factor_execute (hw : Cslib.WordRAM.logWidth 12 (volume n m r) ≤ w) :
    ∃ F : Raw n n, ∃ j, Built G u w j F ∧ Represents (lapOutcome G hr u) F ∧
      j ≤ factorTime n m r (lapOutcome G hr u) := by
  let a := problem G 0 0
  obtain ⟨wide,fit⟩ := width a r ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 12)).trans hw)
  obtain ⟨s,init,src⟩ := prepare_spec G 0 0 u wide fit
  obtain ⟨t,f,run,ok,cap,_,stored,ptr,_⟩ := builder_nonneg_spec (fun _ => le_rfl) hr src
  have out : slice 7 resultEnc w ⟨n,f⟩ t := by
    apply result_slice ptr stored
    have eq := (arena a r).layout
    have off : (arena a r).tickets = Refinement.cache a+1+1 := rfl
    change f.ops.length ≤ (a.n+1)*((a.m+a.n)*r) at cap
    change Refinement.cache a+3*f.ops.length+a.n+5 ≤ 2^w
    omega
  obtain ⟨j,le,exec⟩ := init.within.seq run
  have pc : factorProgram.size < 2^12 := by decide
  exact ⟨_,j+1,out.halt exec (pc.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_right 12 (Nat.succ_pos _)).trans hw))),ok,Nat.add_le_add_right le 1⟩

def meanDraws (n m r : ℕ) := 2 * (m+n) * r * (1 + Nat.clog 2 n)
def setupLimit (n m r q : ℕ) :=
  prepTime n + (fixed n m r + (rate ((m+n)*r)+109)*q) + 1

theorem path_budget : budget n m r (lapOutcome G hr u) ≤
    fixed n m r + (rate ((m+n)*r)+109)*(lapOutcome G hr u).draws :=
  budget_le_nonneg (nn := fun _ => le_rfl) (G := G) (d := 0) (lap_path G hr u)

/-- A single distribution of actual executions witnesses all three
bounds, including time and output length on unsuccessful runs. -/
theorem represented_trial (B : Bins) (he : 0 < ε) (half : ε ≤ 1/2) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (hw : Cslib.WordRAM.logWidth 12 (volume n m r) ≤ w) :
    ∃ (factor : LapTape n m r → Raw n n) (steps : LapTape n m r → ℕ),
      (∀ t, Built G t w (steps t) (factor t)) ∧
      (∀ t, Represents (lapOutcome G hr t) (factor t)) ∧
      lapTrial B G hr (fun t => failureIndicator (Approximates G ε (factor t))) ≤ 1 / (k:ℝ) ∧
      lapTrial B G hr (fun t => ((factor t).ops.length : ℝ)) ≤ meanDraws n m r ∧
      lapTrial B G hr (fun t => (steps t : ℝ)) ≤ setupLimit n m r (meanDraws n m r) := by
  choose f j run rep time using fun t => factor_execute G hr t hw
  refine ⟨f,j,run,rep,lap_factor_failure B G hr he half hk copies _
    (fun t ok => factor_approx G (rep t) ok),?_,?_⟩
  · refine (lap_mean B G hr (a := 0) (b := 1) zero_le_one ?_).trans_eq ?_
    · intro t
      rw [zero_add,one_mul]
      exact_mod_cast (rep t).length
    unfold meanDraws
    push_cast
    ring
  refine (lap_mean B G hr (a := (prepTime n:ℝ) + fixed n m r + 1)
    (b := (rate ((m+n)*r):ℝ) + 109) (by positivity) ?_).trans_eq ?_
  · intro t
    have bound := time t
    unfold factorTime at bound
    have pay := path_budget G hr t
    exact_mod_cast (show j t ≤ prepTime n + fixed n m r + 1 +
      (rate ((m+n)*r)+109)*(lapOutcome G hr t).draws by omega)
  unfold setupLimit meanDraws
  push_cast
  ring

theorem factor_trial (B : Bins) (he : 0 < ε) (half : ε ≤ 1/2) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (hw : Cslib.WordRAM.logWidth 12 (volume n m r) ≤ w) :
    ∃ (factor : LapTape n m r → Raw n n) (steps : LapTape n m r → ℕ),
      (∀ t, Built G t w (steps t) (factor t)) ∧
      lapTrial B G hr (fun t => failureIndicator (Approximates G ε (factor t))) ≤ 1 / (k:ℝ) ∧
      lapTrial B G hr (fun t => ((factor t).ops.length : ℝ)) ≤ meanDraws n m r ∧
      lapTrial B G hr (fun t => (steps t : ℝ)) ≤ setupLimit n m r (meanDraws n m r) := by
  obtain ⟨f,j,run,_,rest⟩ := represented_trial G hr B he half hk copies hw
  exact ⟨f,j,run,rest⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Laplacian
