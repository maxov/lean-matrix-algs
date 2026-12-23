/-
  Main theorem over ordered fields. Mathlib is used only in the optional
  specialization to real numbers. All statements here are finite.
-/
import Applications.Cut.Uniform.Routing.Theory.Scale
import Applications.Cut.Uniform.Spectral.Theory.Basic
import Applications.Cut.Uniform.Network.Theory.WalkChoice

namespace UniformCut
open Std Lean.Grind CutCertificate Sides Scale
variable {V E T I R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
  [DecidableEq V] [DecidableEq E] [DecidableEq T]
  {vs : List V} {es : List E} {src dst : E → V} {A ell K : R}
  {ts : List T} {js : List (E ⊕ I)} {u base : E → R} {L : R → R} {k : Nat}

/-- There is a completed sequence of threshold decisions. Its start minimizes
    expansion among the test cuts and its end has a price-game certificate.
    Every completed sequence from this start satisfies the same guarantee.
    Quantifying over all feasible cuts avoids a choice of minimizer. -/
theorem deterministic (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i))
    (sch : Schedule vs es ts js K L base k)
    (hu : ∀ e, 0 < u e) (ha : 1 ≤ 2*A) (hK : 1 ≤ K)
    (is : List I) (test : I → Side R vs) (ne : is ≠ []) (allI : ∀ i, i ∈ is)
    (cover : ∀ S : Side R vs, Covers vs (Start.cut vs es u src dst S)
      (fun i => Start.cut vs es u src dst (test i)) K)
    (fuel : Nat) (budget : K < 2^fuel) :
    ∃ i, (∀ j, value vs es u src dst (test i) ≤ value vs es u src dst (test j)) ∧
    (∃ n Y, Search.Run (Improves vs es src dst u A)
      (Stops vs es src dst ts js K A ell L base u test) (test i) n Y ∧
      n < fuel ∧ (2:R)^n ≤ K) ∧
    (∀ n Y, Search.Run (Improves vs es src dst u A)
      (Stops vs es src dst ts js K A ell L base u test) (test i) n Y →
      ∀ Z : Side R vs, value vs es u src dst Y ≤ 8528 * A * value vs es u src dst Z) := by
  obtain ⟨i, best, start⟩ := Start.initial g conn hu is test K ne allI hK cover
  have decision := search_oracle g par conn incident sch hK hu ha test (test i) best cover
  have pos := value_pos g conn hu
  obtain ⟨n,Y,run,lt,limit,_⟩ := Search.bounded _ _ _ _ fuel pos start budget decision
  exact ⟨i,best,⟨n,Y,run,lt,limit⟩,fun _ _ other => other.correct pos decision⟩

end UniformCut
