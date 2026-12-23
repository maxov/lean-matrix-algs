import Algorithms.Graph.FairFlow.Theory.Hierarchy
import Algorithms.Graph.FairFlow.Theory.SeedTable

/-! A scalar certificate of acceptance. Each term is nonnegative,
so defects on different edges or vertices cannot cancel. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (s t : V) (a : ℝ) (S : Finset V) (f : E → ℝ)

def loadError := ∑ i, max (|f i|-G.cap i) 0

def acrossError := ∑ i, max (|G.cross S i| *G.cap i-a*(G.cross S i*f i)) 0

def massError := ∑ v, G.imbalance s t S f v * G.imbalance s t S f v

def scoreWith (penalty : ℝ) :=
  1-polarity s t S + G.loadError f + penalty + G.massError s t S f

def validationScore := G.scoreWith s t S f (G.acrossError a S f)

private theorem excess (x y : ℝ) : max (x-y) 0 = 0 ↔ x ≤ y :=
    ⟨fun h => sub_nonpos.mp ((le_max_left _ _).trans h.le),
      fun h => max_eq_right (sub_nonpos.mpr h)⟩

theorem scoreWith_zero {penalty : ℝ} (cross : 0 ≤ penalty) :
    G.scoreWith s t S f penalty = 0 ↔ Separates s t S ∧ G.Bounded f 1 ∧
      G.net f = pair s t (G.sent S f) ∧ penalty = 0 := by
  have sep : 0 ≤ 1-polarity s t S ∧ (1-polarity s t S = 0 ↔ s ∈ S ∧ t ∉ S) := by
    by_cases h : s ∈ S <;> by_cases k : t ∈ S <;> norm_num [polarity,h,k]
  have m (i : E) (_ : i ∈ univ) : 0 ≤ max (|f i|-G.cap i) 0 := le_max_right _ _
  have z (i : V) (_ : i ∈ univ) : 0 ≤ G.imbalance s t S f i * G.imbalance s t S f i :=
    mul_self_nonneg _
  have load : 0 ≤ G.loadError f := sum_nonneg m
  have mass : 0 ≤ G.massError s t S f := sum_nonneg z
  have add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x+y = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h; constructor <;> linarith
    rintro ⟨rfl,rfl⟩; exact add_zero _
  rw [scoreWith,add (add_nonneg (add_nonneg sep.1 load) cross) mass,
    add (add_nonneg sep.1 load) cross,add sep.1 load,sep.2,loadError,massError,
    sum_eq_zero_iff_of_nonneg m,sum_eq_zero_iff_of_nonneg z,Separates,Bounded,funext_iff]
  simp only [mem_univ,forall_const,excess,mul_eq_zero,or_self,imbalance,Pi.sub_apply,
    sub_eq_zero,one_mul]
  tauto

theorem validationScore_zero :
    G.validationScore s t a S f = 0 ↔ G.accepts s t a S f = true := by
  have n (i : E) (_ : i ∈ univ) : 0 ≤ max (|G.cross S i| *G.cap i-a*(G.cross S i*f i)) 0 :=
    le_max_right _ _
  rw [validationScore,scoreWith_zero _ _ _ _ _ (show 0 ≤ G.acrossError a S f from sum_nonneg n),
    acrossError,sum_eq_zero_iff_of_nonneg n,accepts,decide_eq_true_eq,Separates,Bounded,funext_iff]
  simp only [mem_univ,forall_const,excess]
  tauto

end GraphAlgorithms.Congestion.Network
