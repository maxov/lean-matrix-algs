/-
  The price distributions are determined by the list of estimated scores.
  This module checks the normalization used in the game and constructs traces
  by replaying an arbitrary sequence of estimates indexed by distinct rounds.
-/
import Applications.Cut.Uniform.Weights.Theory.Basic
namespace UniformCut.Weights
open Std Lean.Grind CutCertificate
variable {T I R : Type} [Field R]

def normalize (tests : List I) (w : I → R) (i : I) : R := (total tests w)⁻¹ * w i

/-- Prices when the sequence starts from w. The estimates of future rounds
    have no influence on the prices returned for a given round. -/
def generate [DecidableEq T] (tests : List I) (K : R) (est : T → I → R) :
    List T → (I → R) → T → I → R
  | [], _, _ => fun _ => 0
  | t :: ts, w, u => if u = t then normalize tests w
                      else generate tests K est ts (step K w (est t)) u

theorem Trace.congr {tests : List I} {K : R} {est p p' : T → I → R}
    {ts : List T} {w : I → R} (tr : Trace tests K est p ts w)
    (h : ∀ t, t ∈ ts → p t = p' t) : Trace tests K est p' ts w := by
  induction ts generalizing w with
  | nil => exact tr
  | cons t ts ih =>
    rw [Trace] at tr ⊢
    have he := h t (List.mem_cons_self ..)
    exact ⟨by rw [← he]; exact tr.1, ih tr.2 (fun u hu => h u (List.mem_cons_of_mem t hu))⟩

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem positive_sum {tests : List I} {w : I → R} (hne : tests ≠ []) (hw : ∀ i, 0 < w i) :
    0 < total tests w := by
  cases tests with
  | nil => contradiction
  | cons i is => exact Preorder.lt_of_lt_of_le (hw i) (term_le _ hw (List.mem_cons_self ..))

theorem weights_positive {w e : I → R} {K : R} (hK : 1 ≤ K)
    (hw : ∀ i, 0 < w i) (he : ∀ i, 0 ≤ e i) :
    ∀ i, 0 < step K w e i := by
  have hp : 0 < K := by grind
  exact fun i => OrderedRing.mul_pos (hw i) (step_pos (OrderedRing.mul_pos hp hp) (he i))

theorem generate_trace [DecidableEq T] (ts : List T) (tests : List I) (K : R)
    (est : T → I → R) (hK : 1 ≤ K) (hne : tests ≠ []) (hest : ∀ t i, 0 ≤ est t i)
    (distinct : ts.Nodup) (w : I → R) (pos : ∀ i, 0 < w i) :
    Trace tests K est (generate tests K est ts w) ts w := by
  induction ts generalizing w with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨fresh, distinct'⟩ := List.nodup_cons.mp distinct
    rw [Trace]
    constructor
    · intro i
      have ne := Preorder.ne_of_gt (positive_sum hne pos)
      rw [generate, ite_eq_left rfl, normalize, ← Semiring.mul_assoc,
        Field.mul_inv_cancel ne, Semiring.one_mul]
    · apply (ih distinct' _ (weights_positive hK pos (hest t))).congr
      intro u hu
      have hut : u ≠ t := by intro eq; subst u; exact fresh hu
      conv => rhs; rw [generate, ite_eq_right hut]

theorem distribution_from (ts : List T) (tests : List I) (K : R) (est p : T → I → R)
    (hK : 1 ≤ K) (hne : tests ≠ []) (hest : ∀ t i, 0 ≤ est t i)
    (w : I → R) (pos : ∀ i, 0 < w i) (updates : Trace tests K est p ts w) :
    ∀ t, t ∈ ts → (∀ i, 0 < p t i) ∧ total tests (p t) = 1 := by
  induction ts generalizing w with
  | nil => intro t h; cases h
  | cons a ts ih =>
    rw [Trace] at updates
    intro t ht
    rcases List.mem_cons.mp ht with (rfl | ht')
    · have hW := positive_sum hne pos
      have hp : p t = normalize tests w := by
        funext i
        unfold normalize
        have e := congrArg ((total tests w)⁻¹ * ·) (updates.1 i)
        rw [← Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hW), Semiring.one_mul] at e
        exact e.symm
      rw [hp]
      constructor
      · exact fun i => OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr hW) (pos i)
      · unfold normalize
        rw [total_scale, Field.inv_mul_cancel (Preorder.ne_of_gt hW)]
    · exact ih _ (weights_positive hK pos (hest a)) updates.2 t ht'

theorem distribution (ts : List T) (tests : List I) (K : R) (est p : T → I → R)
    (hK : 1 ≤ K) (hne : tests ≠ []) (hest : ∀ t i, 0 ≤ est t i)
    (updates : Trace tests K est p ts (fun _ => 1)) :
    ∀ t, t ∈ ts → (∀ i, 0 < p t i) ∧ total tests (p t) = 1 :=
  distribution_from ts tests K est p hK hne hest (fun _ => 1)
    (fun _ => OrderedRing.zero_lt_one) updates

end UniformCut.Weights
