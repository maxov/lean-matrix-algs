import Algorithms.Graph.Congestion.Theory.Flow

/-! Partitions represented by vertex labels. Unused labels have empty fibres.
Refinements need no nesting assumption on the two input partitions. -/

noncomputable section
namespace GraphAlgorithms.Congestion
open Finset

variable {V E A : Type}

/-- Choose one vertex label per nonempty fibre, even for tuple-valued keys. -/
def label (k : V → A) (x : V) : V :=
  Classical.choose (show ∃ y, k y = k x from ⟨x,rfl⟩)

theorem label_eq (k : V → A) (x y : V) : label k x = label k y ↔ k x = k y := by
  have ok (z : V) : k (label k z) = k z :=
    Classical.choose_spec (show ∃ w, k w = k z from ⟨z,rfl⟩)
  constructor
  · intro h
    exact (ok x).symm.trans ((congrArg k h).trans (ok y))
  intro h
  unfold label
  congr 1
  funext z
  rw [h]

def refineBy (P Q : V → V) := label fun x => (P x, Q x)

@[simp] theorem refine_eq (P Q : V → V) (x y : V) :
    refineBy P Q x = refineBy P Q y ↔ P x = P y ∧ Q x = Q y := by
  simp [refineBy, label_eq]

def Finer (P Q : V → V) := ∀ x y, P x = P y → Q x = Q y

variable [DecidableEq V] [Fintype V]

def block (P : V → V) (x : V) := univ.filter fun v => P v = x

@[simp] theorem mem_block {P : V → V} {x v : V} : v ∈ block P x ↔ P v = x := by
  simp [block]

def Agrees (P : V → V) (d b : V → ℝ) :=
  ∀ x, ∑ v ∈ block P x, d v = ∑ v ∈ block P x, b v

theorem Agrees.coarsen {P Q : V → V} {d b : V → ℝ} (h : Agrees P d b)
    (fine : Finer P Q) : Agrees Q d b := by
  intro x
  rw [← sum_fiberwise (block Q x) P d, ← sum_fiberwise (block Q x) P b]
  apply sum_congr rfl
  intro y _
  by_cases ne : ∃ v, Q v = x ∧ P v = y
  · obtain ⟨v,rfl,rfl⟩ := ne
    have eq : (block Q (Q v)).filter (fun z => P z = P v) = block P (P v) := by
      ext z
      simp only [mem_filter, mem_block, and_iff_right_iff_imp]
      exact fine z v
    rw [eq, h]
  have eq : (block Q x).filter (fun z => P z = y) = ∅ := by
    ext z
    simp only [mem_filter, mem_block, notMem_empty, iff_false]
    exact fun hz => ne ⟨z,hz⟩
  simp [eq]

namespace Network
variable (G : Network V E) [Fintype E]

/-- Boundary degree counts each crossing edge once at each endpoint. -/
def degree (P : V → V) (v : V) : ℝ :=
  ∑ e, if P (G.src e) = P (G.dst e) then 0 else |G.column e v| * G.cap e

omit [Fintype V] in
theorem degree_nonneg (P : V → V) (v : V) : 0 ≤ G.degree P v := by
  apply sum_nonneg
  intro e _
  split
  · exact le_rfl
  exact mul_nonneg (abs_nonneg _) (G.nonneg e)

omit [Fintype V] in
theorem degree_mono {P Q : V → V} (fine : Finer P Q) (v : V) :
    G.degree Q v ≤ G.degree P v := by
  apply sum_le_sum
  intro e _
  have := fine (G.src e) (G.dst e)
  have nn := mul_nonneg (abs_nonneg (G.column e v)) (G.nonneg e)
  split_ifs <;> grind

omit [Fintype V] in
theorem degree_refine (P Q : V → V) (v : V) :
    G.degree (refineBy P Q) v ≤ G.degree P v + G.degree Q v := by
  unfold degree
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have nn := mul_nonneg (abs_nonneg (G.column e v)) (G.nonneg e)
  simp only [refine_eq]
  split_ifs <;> grind

omit [Fintype V] in
theorem degree_sum (P : V → V) (S : Finset V) :
    ∑ v ∈ S, G.degree P v =
      ∑ e, if P (G.src e) = P (G.dst e) then 0 else
        (if G.src e ∈ S then G.cap e else 0) + (if G.dst e ∈ S then G.cap e else 0) := by
  unfold degree
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : P (G.src e) = P (G.dst e)
  · simp [h]
  have ne : G.src e ≠ G.dst e := fun he => h (congrArg P he)
  have eq (v : V) : |G.column e v| * G.cap e =
      (if G.src e = v then G.cap e else 0) + (if G.dst e = v then G.cap e else 0) := by
    unfold column
    split_ifs <;> grind
  simp [h,eq,sum_add_distrib]

theorem block_degree (P : V → V) (x : V) :
    ∑ v ∈ block P x, G.degree P v = G.cut (block P x) := by
  rw [G.degree_sum]
  apply sum_congr rfl
  intro e _
  simp only [cross, mem_block]
  split_ifs <;> grind

/-- Redistribute the mass of each part proportionally to its boundary degree.
For a closed part the test forces zero mass. -/
def spread (P : V → V) (d : V → ℝ) (v : V) : ℝ :=
  ((∑ x ∈ block P (P v), d x) / G.cut (block P (P v))) * G.degree P v

def Tests (P : V → V) (d : V → ℝ) : Prop :=
  ∀ x, |∑ v ∈ block P x, d v| ≤ G.cut (block P x)

theorem spread_spec {P : V → V} {d : V → ℝ} (h : G.Tests P d) :
    Agrees P (G.spread P d) d ∧ ∀ v, |G.spread P d v| ≤ G.degree P v := by
  constructor
  · intro x
    calc
      _ = ∑ v ∈ block P x, ((∑ z ∈ block P x, d z) / G.cut (block P x)) * G.degree P v :=
        sum_congr rfl fun v hv => by rw [spread, mem_block.mp hv]
      _ = _ := by
        rw [← mul_sum, G.block_degree]
        by_cases zero : G.cut (block P x) = 0
        · have hz := abs_nonpos_iff.mp ((h x).trans zero.le)
          simp [hz]
        exact div_mul_cancel₀ _ zero
  intro v
  rw [spread, abs_mul, abs_div, abs_of_nonneg (G.degree_nonneg _ _),
    abs_of_nonneg (G.cut_nonneg _)]
  apply mul_le_of_le_one_left (G.degree_nonneg _ _)
  by_cases z : G.cut (block P (P v)) = 0
  · simp [z]
  exact (div_le_one (lt_of_le_of_ne (G.cut_nonneg _) (Ne.symm z))).mpr (h _)

end Network
end GraphAlgorithms.Congestion
