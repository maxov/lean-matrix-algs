import Algorithms.Graph.Congestion.Theory.FastExtract
import Algorithms.Graph.Congestion.Theory.Progress

/-! One cut-matching call. The two sides may have unequal masses.
The source includes a buffer to pay for the root star. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E]
  (G : Network V E) (P : V → V) (A W L : Finset V) (ε φ : ℝ)

def gameSpokes := G.spokes A P (ε*φ/2)
  (fun v => φ * masked (W ∩ L) (G.rootWeight P A) v + ε*φ*G.rootWeight P A v)
  (fun v => 12*φ * masked (W \ L) (G.rootWeight P A) v)

variable {ε φ}
theorem game_nonneg (he : 0 ≤ ε) (hp : 0 ≤ φ) :
    ∀ i v, v ∈ A → 0 ≤ G.gameSpokes P A W L ε φ i v := by
  rintro (_|(_|_)) v hv
  · exact mul_nonneg (by positivity) (G.degree_nonneg _ _)
  · exact mul_nonneg (by positivity) (by unfold masked; split; exacts [G.degree_nonneg _ _,le_rfl])
  exact add_nonneg (mul_nonneg hp (by unfold masked; split; exacts [G.degree_nonneg _ _,le_rfl]))
    (mul_nonneg (by positivity) (G.degree_nonneg _ _))

variable [Fintype V] {G P A W L} {ps : List (V → V)} {κ : ℝ}

theorem BoundaryFlow.game_call (h : G.BoundaryFlow (last id ps) A κ)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 ≤ φ) (W L : Finset V) :
    let c := G.gameSpokes (last id ps) A W L ε φ
    ∀ Q ∈ levels id ps, ∀ x, (∑ i, ∑ v ∈ block Q x ∩ A, c i v) ≤
      (13*φ+ε*φ/2)*(κ+2) * G.cut (block Q x) := by
  let c := G.gameSpokes (last id ps) A W L ε φ
  dsimp only
  intro Q hq x
  have b := (h.local_bounds hq x).2
  rw [Fintype.sum_option,Fintype.sum_bool,← sum_add_distrib,← sum_add_distrib,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ 13*φ + ε*φ/2))
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  let d := G.rootWeight (last id ps) A
  have nd : 0 ≤ φ*d v := mul_nonneg hp (G.degree_nonneg _ _)
  have err := mul_le_mul_of_nonneg_right small nd
  change ε*φ/2*d v + (φ*masked (W ∩ L) d v + ε*φ*d v + 12*φ*masked (W \ L) d v) ≤ _ * d v
  by_cases a : v ∈ W <;> by_cases l : v ∈ L <;>
    simp [masked,a,l] <;> linarith

def leftMass (W L : Finset V) (d : V → ℝ) (v : V) := masked (W ∩ L) d v / 24

variable {S : Finset (V ⊕ Option Bool)} {j : E ⊕ Option Bool × V → ℝ}
  {nn : ∀ i v, v ∈ A → 0 ≤ G.gameSpokes P A W L ε φ i v}

def gameTransfers (G : Network V E) (P : V → V) (A W L : Finset V) (φ : ℝ)
    (S : Finset (V ⊕ Option Bool)) (j : E ⊕ Option Bool × V → ℝ) :=
  let U := W \ leaves S
  let d := G.rootWeight P A
  (G.induced A).fastExtract (leftMass U L d) (masked (U \ L) d)
    (fun i => 1/(12*φ) * G.starFlow A S j i)

def gameExtraction (G : Network V E) (P : V → V) (A W L : Finset V) (φ : ℝ)
    (S : Finset (V ⊕ Option Bool)) (j : E ⊕ Option Bool × V → ℝ) :=
  let z := G.gameTransfers P A W L φ S j
  (z.matrix,z.charge)

def gameEdits (G : Network V E) (P : V → V) (A W L : Finset V) (φ : ℝ)
    (S : Finset (V ⊕ Option Bool)) (j : E ⊕ Option Bool × V → ℝ) :=
  (G.gameTransfers P A W L φ S j).splices

theorem Fair.game_supply
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 < φ) (sub : W ⊆ A) :
    let U := W \ leaves S
    let d := G.rootWeight P A
    let f := fun i => 1/(12*φ) * G.starFlow A S j i
    (∀ v, leftMass U L d v - masked (U \ L) d v ≤ (G.induced A).net f v) ∧
      (∀ v, 0 ≤ leftMass U L d v) ∧ (∀ v, 0 ≤ masked (U \ L) d v) ∧
      (G.induced A).Bounded f (1/(12*φ)) := by
  let Y := A \ leaves S
  let U := W \ leaves S
  let d := G.rootWeight P A
  let b := leftMass U L d
  let w := masked (U \ L) d
  have nd (v : V) : 0 ≤ d v := G.degree_nonneg _ _
  have nb (v) : 0 ≤ b v := by
    unfold b leftMass masked
    split; exacts [div_nonneg (nd v) (by norm_num),by simp]
  have nw (v) : 0 ≤ w v := by unfold w masked; split; exacts [nd v,le_rfl]
  let f := G.starFlow A S j
  obtain ⟨hf,gain⟩ := h.star_gain (by positivity)
  have point (v : V) : 12*φ*b v ≤ (G.induced Y).net f v + 12*φ*w v := by
    by_cases hy : v ∈ Y
    · have g : (G.induced A).incident (leaves S) v +
          (φ*masked (W ∩ L) d v + ε*φ*d v) ≤ (1+ε) *
            ((G.induced Y).net f v + 12*φ*masked (W \ L) d v + ε*φ/2*d v) := gain v hy
      have z := (G.induced A).incident_nonneg (leaves S) v
      have c := mul_le_mul_of_nonneg_right small (mul_nonneg (mul_nonneg he hp.le) (nd v))
      have ns : v ∉ leaves S := (mem_sdiff.mp hy).2
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+ε)
      have e := mul_le_mul_of_nonneg_right small (mul_nonneg hp.le (nd v))
      by_cases a : v ∈ W <;> by_cases l : v ∈ L <;>
        simp [w,b,leftMass,U,masked,ns,a,l] at g ⊢ <;> linarith
    have z : (G.induced Y).net f v = 0 := sum_eq_zero fun e _ => hf.inactive hy e
    have no : v ∉ U := fun h => hy (sdiff_subset_sdiff sub (Subset.refl _) h)
    simp [b,w,leftMass,masked,no,z]
  have onA : (G.induced A).Bounded f 1 := by
    rw [← G.induced_inter (show Y ⊆ A from sdiff_subset)] at hf
    exact hf.lift Y zero_le_one
  let k := 1/(12*φ)
  have load : (G.induced A).Bounded (fun e => k*f e) k := by
    intro e
    have kp : 0 ≤ k := by unfold k; positivity
    rw [abs_mul,abs_of_nonneg kp]
    exact mul_le_mul_of_nonneg_left (by simpa using onA e) kp
  have covers (v) : b v - w v ≤ (G.induced A).net (fun e => k*f e) v := by
    rw [net_smul]
    change b v - w v ≤ 1/(12*φ) * (G.induced Y).net f v
    rw [one_div,le_inv_mul_iff₀ (by positivity)]
    linarith [point v]
  exact ⟨covers,nb,nw,load⟩

theorem game_support {U : Finset V} (L : Finset V) (d : V → ℝ)
    {f : E → ℝ} {k : ℝ} (sub : U ⊆ A) (load : (G.induced A).Bounded f k) :
    (live (leftMass U L d)).card + (live (masked (U \ L) d)).card ≤ A.card ∧
      (live f).card ≤ (live (G.induced A).cap).card := by
  let b := leftMass U L d
  let w := masked (U \ L) d
  have lb : live b ⊆ U ∩ L := by
    intro v hv
    by_contra z
    exact (mem_live b v).mp hv (by simp only [b,leftMass,masked,ite_eq_right z,zero_div])
  have lw : live w ⊆ U \ L := by
    intro v hv
    by_contra z
    exact (mem_live w v).mp hv (by simp only [w,masked,ite_eq_right z])
  have ca := card_le_card sub
  have le : (live b).card + (live w).card ≤ A.card := by
    have := card_le_card lb
    have := card_le_card lw
    have := card_sdiff_add_card_inter U L
    omega
  have sub : live f ⊆ live (G.induced A).cap := by
    intro e m
    rw [mem_live] at m ⊢
    intro eq
    exact m (abs_nonpos_iff.mp (by simpa [eq] using load e))
  exact ⟨le,card_le_card sub⟩

theorem Fair.game_matching
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 < φ) (sub : W ⊆ A) :
    let U := W \ leaves S
    let d := G.rootWeight P A
    let z := G.gameExtraction P A W L φ S j
    (G.induced A).Matching z.1 (leftMass U L d) (masked (U \ L) d) (1/(12*φ)) ∧
      (entries z.1).card ≤ A.card + (live (G.induced A).cap).card ∧
      (G.induced A).Extraction (leftMass U L d) (masked (U \ L) d)
        (fun i => 1/(12*φ) * G.starFlow A S j i) ∅ z.1 z.2 ∧
      z.2 ≤ A.card + 3*(live (G.induced A).cap).card ∧
      (∀ k : ℕ, Fintype.card V < 2^k →
        G.gameEdits P A W L φ S j ≤ 4*z.2*(1+3*k)) ∧
      (G.gameTransfers P A W L φ S j).entries.length ≤
        A.card + (live (G.induced A).cap).card := by
  let U := W \ leaves S
  let d := G.rootWeight P A
  let b := leftMass U L d
  let w := masked (U \ L) d
  let f := G.starFlow A S j
  let k := 1/(12*φ)
  obtain ⟨covers,nb,nw,load⟩ := h.game_supply he small hp sub
  change ∀ v, b v - w v ≤ (G.induced A).net (fun e => k*f e) v at covers
  change (G.induced A).Bounded (fun e => k*f e) k at load
  obtain ⟨run,count,_⟩ := fastExtract_spec covers nb nw
  obtain ⟨m,num⟩ := run.bounded load nw
  obtain ⟨le,numEdges⟩ := game_support L d (show U ⊆ A from sdiff_subset.trans sub) load
  change (live b).card + (live w).card ≤ A.card at le
  refine ⟨m,num.trans (Nat.add_le_add_right le _),run,count.trans ?_,
    (fun _ size => fast_splices size covers nb nw),(fast_entries covers nb nw).trans ?_⟩
  · simp only [credit,pending,sdiff_empty]
    omega
  · unfold pending
    omega

end GraphAlgorithms.Congestion.Network
