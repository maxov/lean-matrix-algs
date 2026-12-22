import Algorithms.Graph.Congestion.Theory.Cancel

/-! Path decomposition as a sequence of dynamic-tree operations.
A phase follows a positive source to the root of its tree. It either
sends flow there, links the root to a different tree, or cancels a cycle.
Charge one phase plus one cut for each exhausted tree edge. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

def augment (M : V → V → ℝ) (s t : V) (q : ℝ) (x y : V) :=
  M x y + if s = x ∧ t = y then q else 0

def pending (b r : V → ℝ) (f : E → ℝ) :=
  (live b).card + (live r).card + (live f).card

/-- Each live edge can be linked and cut at most once. -/
def credit (b r : V → ℝ) (f : E → ℝ) (F : Finset E) :=
  pending b r f + (live f \ F).card + (live f).card

def cuts (F : Finset E) (f' : E → ℝ) := (F \ live f').card

inductive Extraction (G : Network V E) :
    (V → ℝ) → (V → ℝ) → (E → ℝ) → Finset E → (V → V → ℝ) → ℕ → Prop
  | done {b r f F} (empty : ∀ v, b v = 0) : Extraction G b r f F 0 0
  | link {b r f F M a s t e} (hs : 0 < b s) (p : G.follows f F s t) (rt : G.root f F t)
      (no : ¬0 < r t) (nz : f e ≠ 0) (out : G.tailAt f e = t)
      (dis : ¬G.follows f F (G.headAt f e) t)
      (rest : Extraction G b r f (insert e F) M a) : Extraction G b r f F M (a+1)
  | cancel {b r f F M a s t e A g q} (hs : 0 < b s) (p : G.follows f F s t) (rt : G.root f F t)
      (no : ¬0 < r t) (nz : f e ≠ 0) (out : G.tailAt f e = t)
      (path : G.Along f (G.headAt f e) t A g) (sub : live g ⊆ F) (qp : 0 < q)
      (pay : ∀ i, |f i - loopFlow f g e q i| + |loopFlow f g e q i| = |f i|)
      (sat : (live (f-loopFlow f g e q)).card < (live f).card)
      (rest : Extraction G b r (f-loopFlow f g e q) (F ∩ live (f-loopFlow f g e q)) M a) :
      Extraction G b r f F M (a+1+cuts F (f-loopFlow f g e q))
  | send {b r f F M a s t A g q} (hs : 0 < b s) (ht : 0 < r t) (rt : G.root f F t)
      (path : G.Along f s t A g) (sub : live g ⊆ F)
      (qp : 0 < q) (bs : q ≤ b s) (rs : q ≤ r t)
      (pay : ∀ i, |f i - q*g i| + |q*g i| = |f i|)
      (sat : pending (debit b s q) (debit r t q) (f-fun i => q*g i) < pending b r f)
      (rest : Extraction G (debit b s q) (debit r t q)
        (f-fun i => q*g i) (F ∩ live (f-fun i => q*g i)) M a) :
      Extraction G b r f F (augment M s t q) (a+1+cuts F (f-fun i => q*g i))

variable {b r b' r' : V → ℝ} {f j : E → ℝ} {F : Finset E} {e : E}

omit [DecidableEq V] in
theorem credit_link (sub : F ⊆ live f) (m : f e ≠ 0) (fresh : e ∉ F) :
    credit b r f (insert e F) + 1 ≤ credit b r f F := by
  have next := insert_subset ((mem_live _ _).mpr m) sub
  unfold credit
  rw [card_sdiff_of_subset sub,card_sdiff_of_subset next,card_insert_of_notMem fresh]
  have h := card_le_card next
  rw [card_insert_of_notMem fresh] at h
  omega

omit [DecidableEq V] in
theorem credit_drop (sub : F ⊆ live f) (pay : ∀ i, |f i - j i| + |j i| = |f i|)
    (sat : pending b' r' (f-j) < pending b r f) :
    credit b' r' (f-j) (F ∩ live (f-j)) + 1 + cuts F (f-j) ≤ credit b r f F := by
  have le := live_residual pay
  have unlinked : live (f-j) \ (F ∩ live (f-j)) ⊆ live f \ F := by
    intro i m
    exact mem_sdiff.mpr ⟨le (mem_sdiff.mp m).1,fun h =>
      (mem_sdiff.mp m).2 (mem_inter.mpr ⟨h,(mem_sdiff.mp m).1⟩)⟩
  have := card_le_card unlinked
  have bound := card_le_card (sdiff_subset_sdiff sub (Subset.refl (live (f-j))))
  rw [card_sdiff_of_subset le] at bound
  have := card_le_card le
  unfold credit cuts
  omega

variable {G : Network V E}

/-- The charge is independent of the tie-breaking policy. -/
theorem Extraction.cost {M : V → V → ℝ} {a : ℕ}
    (run : G.Extraction b r f F M a) (h : G.Forest f F) : a ≤ credit b r f F := by
  induction run with
  | done => exact Nat.zero_le _
  | link _ _ rt _ nz out dis _ ih =>
    subst_vars
    have next := h.link nz rt dis
    exact (Nat.add_le_add_right (ih next) _).trans
      (credit_link h.sub nz (fun m => rt _ m rfl))
  | cancel _ _ _ _ _ _ _ _ _ pay sat _ ih =>
    apply (Nat.add_le_add_right (Nat.add_le_add_right (ih (h.retain pay)) _) _).trans
    exact credit_drop h.sub pay (Nat.add_lt_add_left sat _)
  | @send _ _ _ _ _ _ _ _ _ g q _ _ _ _ _ _ _ _ pay sat _ ih =>
    let j := fun i => q*g i
    apply (Nat.add_le_add_right (Nat.add_le_add_right (ih (h.retain (j := j) pay)) _) _).trans
    exact credit_drop (j := j) h.sub pay sat

end GraphAlgorithms.Congestion.Network
