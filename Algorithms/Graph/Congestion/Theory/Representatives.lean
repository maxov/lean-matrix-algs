import Algorithms.Graph.Congestion.Theory.Estimate
import Algorithms.Foundations.Sequence.LastMatch

/-! Refinements with concrete vertex representatives. The choice of names
does not affect the demand inequalities, including empty fibres. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open RAMLib.Sequence Finset
variable {V E : Type} {P Q : V → V} {ps qs : List (V → V)}

def SamePartition (P Q : V → V) := ∀ x y, P x = P y ↔ Q x = Q y

theorem SamePartition.symm (h : SamePartition P Q) : SamePartition Q P :=
  fun x y => (h x y).symm

theorem SamePartition.block_eq [Fintype V] [DecidableEq V] (h : SamePartition P Q) (x : V) :
    block P (P x) = block Q (Q x) := by
  ext v
  simp only [mem_block,h v x]

namespace Network
variable [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E} {K : ℝ}

theorem Below.relabel {d : V → ℝ} {r : ℝ} (b : G.Below ps d r)
    (h : List.Forall₂ SamePartition ps qs) : G.Below qs d r := by
  induction h with
  | nil => simp [Below]
  | @cons P Q ps qs eq _ ih =>
    intro R m y
    rcases List.mem_cons.mp m with rfl | mem
    · rcases eq_empty_or_nonempty (block R y) with empty|⟨x,hx⟩
      · simp [empty,cut,cross]
      rw [← mem_block.mp hx,← eq.block_eq]
      exact b P (by simp) (P x)
    exact ih (fun A a => b A (.tail _ a)) R mem y

theorem Approximates.relabel (ok : G.Approximates ps K) (h : List.Forall₂ SamePartition ps qs) :
    G.Approximates qs K :=
  ⟨fun d r e => (ok.lower d r e).relabel h,fun d r hr b => ok.upper d r hr
    (b.relabel (List.Forall₂.flip (h.imp fun _ _ eq => eq.symm)))⟩

end Network

variable {n : ℕ} (e : V ≃ Fin n)

def labels (P : V → V) (i : Fin n) := e (P (e.symm i))

def refineLabels (P Q : V → V) (x : V) :=
  e.symm (lastMatch (fun i => (labels e P i,labels e Q i)) (e x))

theorem labels_refine (P Q : V → V) :
    labels e (refineLabels e P Q) = lastMatch (fun i => (labels e P i,labels e Q i)) := by
  funext i
  simp only [labels,refineLabels,Equiv.apply_symm_apply]

theorem refineLabels_eq (P Q : V → V) (x y : V) :
    refineLabels e P Q x = refineLabels e P Q y ↔ P x = P y ∧ Q x = Q y := by
  simp [refineLabels,lastMatch_eq,labels]

def concreteLevels (P : V → V) (ps : List (V → V)) :=
  (P :: ps).dropLast.scanr (refineLabels e) (last P ps)

theorem common_labels (P : V → V) (ps : List (V → V)) :
    SamePartition (common P ps) ((P :: ps).dropLast.foldr (refineLabels e) (last P ps)) := by
  induction ps generalizing P with
  | nil => exact fun _ _ => Iff.rfl
  | cons Q qs ih =>
    intro x y
    change common P (Q :: qs) x = common P (Q :: qs) y ↔
      refineLabels e P ((Q :: qs).dropLast.foldr (refineLabels e) (last Q qs)) x =
        refineLabels e P ((Q :: qs).dropLast.foldr (refineLabels e) (last Q qs)) y
    rw [common,refine_eq,refineLabels_eq,ih Q x y]

theorem concreteLevels_same (P : V → V) (ps : List (V → V)) :
    List.Forall₂ SamePartition (levels P ps) (concreteLevels e P ps) := by
  induction ps generalizing P with
  | nil => exact .cons (fun _ _ => Iff.rfl) .nil
  | cons Q qs ih =>
    change List.Forall₂ SamePartition (common P (Q :: qs) :: levels Q qs)
      ((P :: (Q :: qs).dropLast).scanr (refineLabels e) (last Q qs))
    rw [List.scanr_cons]
    exact .cons (common_labels e P (Q :: qs)) (ih Q)

end GraphAlgorithms.Congestion
