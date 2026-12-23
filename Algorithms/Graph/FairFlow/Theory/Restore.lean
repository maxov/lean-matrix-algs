import Algorithms.Graph.FairFlow.Theory.Normalize

/-! A solution in normalized units is also a certificate in original
units after restoring the flow and inserting zeros on omitted edges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

def restore (f : ↥(live G.cap) → ℝ) := G.pad (fun i => f i * G.unitCap)

theorem restore_net (f : ↥(live G.cap) → ℝ) (v : V) :
    G.net (G.restore f) v = G.normalized.net f v * G.unitCap := by
  have eq : G.net (G.restore f) v = ∑ e ∈ live G.cap, G.column e v * G.restore f e := by
    symm
    apply sum_subset (subset_univ _)
    intro e _ no
    simp [restore,pad,no]
  rw [eq,← sum_coe_sort,net,sum_mul]
  apply sum_congr rfl
  intro e _
  rw [restore,pad_at,mul_assoc]
  rfl

variable {G} {s t : V} {S : Finset V} {a ε : ℝ} {f : ↥(live G.cap) → ℝ}

omit [DecidableEq V] in
theorem Bounded.restore (h : G.normalized.Bounded f 1) :
    G.Bounded (G.restore f) 1 := by
  have pos := G.unitCap_pos
  intro e
  by_cases he : e ∈ live G.cap
  · let i : ↥(live G.cap) := ⟨e,he⟩
    have le := mul_le_mul_of_nonneg_right (h i) pos.le
    rw [mul_assoc,normalized,div_mul_cancel₀ _ pos.ne'] at le
    rw [Network.restore,G.pad_at _ i,abs_mul,abs_of_pos pos]
    exact le
  simp [Network.restore,Network.pad,he,G.nonneg]

theorem restore_pair {q : ℝ} (eq : G.normalized.net f = pair s t q) :
    G.net (G.restore f) = pair s t (q*G.unitCap) := by
  funext v
  rw [restore_net,eq,pair,pair,sub_mul,ite_mul,ite_mul,zero_mul]

theorem ApproxMax.restore {q : ℝ} (sep : Separates s t S) (h : G.normalized.ApproxMax s t ε q f)
    (cut : G.normalized.cut S ≤ (1+ε)*q) :
    G.ApproxMax s t ε (q*G.unitCap) (G.restore f) ∧ G.cut S ≤ (1+ε)*(q*G.unitCap) := by
  rw [normalized_cut,div_le_iff₀ G.unitCap_pos,mul_assoc] at cut
  exact ⟨⟨mul_nonneg h.1 G.unitCap_pos.le,h.2.1.restore,restore_pair h.2.2.1,
    fun _ y => (value_le_cut sep y).trans cut⟩,cut⟩

theorem Fair.restore (h : G.normalized.Fair s t a S f) :
    G.Fair s t a S (G.restore f) := by
  have pos := G.unitCap_pos
  obtain ⟨q,eq⟩ := h.conserves
  refine ⟨h.sep,h.feasible.restore,⟨q*G.unitCap,restore_pair eq⟩,?_⟩
  intro e
  by_cases he : e ∈ live G.cap
  · let i : ↥(live G.cap) := ⟨e,he⟩
    have le := mul_le_mul_of_nonneg_right (h.across i) pos.le
    change |G.cross S e| * (G.cap e / G.unitCap) * G.unitCap ≤
      a * (G.cross S e*f i) * G.unitCap at le
    rw [mul_assoc,div_mul_cancel₀ _ pos.ne',mul_assoc a,mul_assoc] at le
    rw [Network.restore,G.pad_at _ i]
    exact le
  simp [Network.restore,Network.pad,he,show G.cap e = 0 by simpa using he]

theorem Fair.sent {f' : E → ℝ} (h : G.Fair s t (1+ε) S f') (pos : 0 ≤ ε) :
    G.ApproxMax s t ε (G.sent S f') f' ∧ G.cut S ≤ (1+ε)*G.sent S f' := by
  obtain ⟨q,ans,cut⟩ := h.value pos
  rw [G.sent_eq s t S f' h.sep ans.2.2.1]
  exact ⟨ans,cut⟩

end GraphAlgorithms.Congestion.Network
