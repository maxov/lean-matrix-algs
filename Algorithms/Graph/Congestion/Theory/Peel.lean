import Algorithms.Graph.Congestion.Theory.Along

/-! One path subtraction strictly decreases the combined support of
the edge flow and its supply and absorption vectors. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E]

def live {I : Type} [Fintype I] (f : I → ℝ) := univ.filter fun i => f i ≠ 0
@[simp] theorem mem_live {I : Type} [Fintype I] (f : I → ℝ) (i : I) :
    i ∈ live f ↔ f i ≠ 0 := by simp [live]

def debit (b : V → ℝ) (s : V) (q : ℝ) (v : V) := b v - if s = v then q else 0

variable {G : Network V E} {s t : V} {A : Finset V} {f g : E → ℝ}
  {b r : V → ℝ} {q : ℝ}

def pathAmount (f g : E → ℝ) (limit : ℝ) : ℝ :=
  (insert limit ((live g).image (fun i => |f i|))).min' ⟨limit,mem_insert_self _ _⟩

theorem Along.bottleneck (h : G.Along f s t A g) (hs : 0 < b s) (ht : 0 < r t) :
    let q := pathAmount f g (min (b s) (r t))
    0 < q ∧ q ≤ b s ∧ q ≤ r t ∧
      (∀ i, |f i - q*g i| + |q*g i| = |f i|) ∧
      (q = b s ∨ q = r t ∨ ∃ i, f i ≠ 0 ∧ f i - q*g i = 0) := by
  let z := min (b s) (r t)
  have zp : 0 < z := lt_min hs ht
  let costs := insert z ((live g).image (fun i => |f i|))
  intro q
  have mem : q ∈ costs := costs.min'_mem ⟨z,mem_insert_self _ _⟩
  have least (a) (m : a ∈ costs) : q ≤ a := costs.min'_le a m
  have le : q ≤ z := least z (mem_insert_self _ _)
  have prop (i) (hi : g i ≠ 0) : |g i| = 1 ∧ 0 < |f i| ∧
      |f i - q*g i| + |q*g i| = |f i| ∧ (q = |f i| → f i - q*g i = 0) := by
    have bound : q ≤ |f i| := least _ (mem_insert_of_mem
      (mem_image_of_mem _ ((mem_live _ _).mpr hi)))
    have pos : 0 < q := by
      rcases mem_insert.mp mem with e|e
      · exact e.symm ▸ zp
      obtain ⟨j,hj,eq⟩ := mem_image.mp e
      rw [← eq]
      have sig := ((h.sign j).resolve_left ((mem_live _ _).mp hj)).2.2
      exact abs_pos.mpr (by rcases sig with p|p <;> linarith)
    rcases ((h.sign i).resolve_left hi).2.2 with ⟨e,p⟩|⟨e,p⟩
    · rw [abs_of_pos p] at bound
      simp [e,abs_of_pos p,abs_of_pos pos,abs_of_nonneg (sub_nonneg.mpr bound),p]
      grind
    rw [abs_of_neg p] at bound
    simp [e,abs_of_neg p,abs_of_pos pos,abs_of_nonpos (show f i + q ≤ 0 by linarith)]
    grind
  have qp : 0 < q := by
    rcases mem_insert.mp mem with e|e
    · exact e.symm ▸ zp
    obtain ⟨j,hj,e⟩ := mem_image.mp e
    exact e ▸ (prop j ((mem_live _ _).mp hj)).2.1
  refine ⟨qp,le.trans (min_le_left _ _),le.trans (min_le_right _ _),?_,?_⟩
  · intro i
    by_cases u : g i = 0
    · simp [u]
    exact (prop i u).2.2.1
  rcases mem_insert.mp mem with e|e
  · rw [e]
    rcases min_choice (b s) (r t) with l|r
    · exact .inl l
    exact .inr (.inl r)
  obtain ⟨j,hj,e⟩ := mem_image.mp e
  have k := prop j ((mem_live _ _).mp hj)
  exact .inr (.inr ⟨j,abs_pos.mp k.2.1,k.2.2.2 e.symm⟩)

omit [Fintype E] in
theorem debit_nn (hb : ∀ v, 0 ≤ b v) (le : q ≤ b s) (v) : 0 ≤ debit b s q v := by
  unfold debit
  split <;> grind

variable [Fintype V]

theorem debit_sub (qp : 0 < q) (le : q ≤ b s) :
    live (debit b s q) ⊆ live b := by
  intro v hv
  simp only [mem_live,debit] at *
  by_cases z : s = v
  · subst v
    by_contra e
    simp [e] at *
    grind
  simp [z] at hv
  exact hv

theorem Along.peel (h : G.Along f s t A g) (hs : 0 < b s) (ht : 0 < r t) :
    let q := pathAmount f g (min (b s) (r t))
    let j := fun i => q*g i
    0 < q ∧ q ≤ b s ∧ q ≤ r t ∧ G.net j = pair s t q ∧
      (∀ i, |f i - j i| + |j i| = |f i|) ∧
      (live (debit b s q)).card + (live (debit r t q)).card + (live (f-j)).card <
        (live b).card + (live r).card + (live f).card := by
  have spec := h.bottleneck hs ht
  generalize pathAmount f g (min (b s) (r t)) = q at spec ⊢
  obtain ⟨qp,bl,rl,edge,sat⟩ := spec
  let j := fun i => q * g i
  refine ⟨qp,bl,rl,?_,edge,?_⟩
  · rw [net_smul,h.divergence]
    ext v
    simp [pair,mul_sub,mul_ite]
  change _ + (live (f-j)).card < _
  have sb := debit_sub qp bl
  have sr := debit_sub qp rl
  have sf : live (f-j) ⊆ live f := by
    intro i hi
    simp only [mem_live,Pi.sub_apply,j] at hi ⊢
    have z := abs_pos.mpr hi
    have p := edge i
    exact abs_pos.mp (by linarith [abs_nonneg (q*g i)])
  have := card_le_card sb
  have := card_le_card sr
  have := card_le_card sf
  rcases sat with e|e|⟨i,nz,z⟩
  · have strict : live (debit b s q) ⊂ live b :=
      ⟨sb,fun k => by simpa [debit,e] using k ((mem_live b s).mpr hs.ne')⟩
    have := card_lt_card strict
    omega
  · have strict : live (debit r t q) ⊂ live r :=
      ⟨sr,fun k => by simpa [debit,e] using k ((mem_live r t).mpr ht.ne')⟩
    have := card_lt_card strict
    omega
  have strict : live (f-j) ⊂ live f :=
    ⟨sf,fun k => ((mem_live _ i).mp (k ((mem_live f i).mpr nz))) z⟩
  have := card_lt_card strict
  omega

end GraphAlgorithms.Congestion.Network
