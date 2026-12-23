/-
Existence of a legal priced response for each positive price distribution.
We construct every column of the resolvent for this existence proof.
-/
import Applications.Cut.Uniform.Cut.Theory.Core
import Applications.Cut.Uniform.Network.Theory.RateGlue

namespace UniformCut
open Std Lean.Grind CutCertificate

variable {V E R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R] [DecidableEq V]
  {vs : List V} {es : List E} {src dst : E → V} {A ell : R} {L : R → R}

theorem exists_walk (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i))
    (k : Nat) (enough : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat))
    (c lam : E → R) (hc : ∀ e, 0 < c e) (hl : ∀ e, 0 < lam e) (unit : total es lam = 1) :
    ∃ (x : Walk V E R) (l : E → R), x.c = c ∧
      Valid vs es src dst ell lam l x ∧ (∀ e, 0 ≤ l e) := by
  obtain ⟨w, h, alpha, beta, hw, hh, hb, mass, dom, inc, rate⟩ :=
    RateGlue.build vs es src dst c lam ell k g.ndV g.allV hc hl unit par.ellpos
      enough par.roots incident
  obtain ⟨P, mix, hP, sp⟩ := Network.exists_resolvent vs es src dst w g.ndV g.allV hw conn
  let dist := fun e => total vs (fun v => mag (P (dst e) v - P (src e) v))
  let tv := fun e => (2:R)⁻¹ * dist e
  let l := fun e => (c e)⁻¹ * (w e * tv e)
  have two : (0:R) < 2 := by grind
  have loads : ∀ e, c e * l e = w e * tv e := by
    intro e
    unfold l
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt (hc e)), Semiring.one_mul]
  have variation : ∀ e, 2 * tv e = dist e := by
    intro e
    unfold tv
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt two), Semiring.one_mul]
  refine ⟨⟨c,w,tv,h,alpha,beta,P⟩, l, rfl,
    ⟨hc,hw,hh,hb,mass,dom,inc,rate,loads,variation,hP,sp,mix⟩, ?_⟩
  intro e
  have dn : 0 ≤ dist e := CutCertificate.total_nonneg vs _ (fun _ => Current.mag_nonneg _)
  have tn := OrderedRing.mul_nonneg (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr two)) dn
  exact OrderedRing.mul_nonneg (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (hc e)))
    (OrderedRing.mul_nonneg (Preorder.le_of_lt (hw e)) tn)

theorem oracle (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i))
    (k : Nat) (enough : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat))
    (c : E → R) (hc : ∀ e, 0 < c e)
    (lam : E → R) (hl : ∀ e, 0 < lam e) (unit : total es lam = 1) :
    Slow.Found vs es src dst c A ∨ ∃ (x : Walk V E R) (l : E → R), x.c = c ∧
      Valid vs es src dst ell lam l x ∧ (∀ e, 0 ≤ l e) ∧ Slow.Gap vs (Voltages.applyP vs x.P) := by
  obtain ⟨x, l, same, v, nn⟩ := exists_walk g par conn incident k enough c lam hc hl unit
  rcases alternative g par v with found | gap
  · rw [same] at found
    exact .inl found
  · exact .inr ⟨x,l,same,v,nn,gap⟩

end UniformCut
