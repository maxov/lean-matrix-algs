/-
  The deterministic theorem for the completed sequence of fast responses.
  The per-round spectral inequality is on centered functions. The theorem
  derives the test-cut estimates and the target outflow before invoking the
  price game. All currents and reciprocal capacities use the final scale
  for their bounds, even when the walks were obtained at earlier scales.
-/
import Applications.Cut.Uniform.Network.Theory.Escape
import Applications.Cut.Uniform.Game.Theory.Basic

namespace UniformCut.Fast
open Std Lean.Grind CutCertificate Current Escape

variable {R V E T I : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R] [DecidableEq E] [DecidableEq V]

/-- The inputs b and phi represent the balance and original expansion of
    the arbitrary competing cut target. Only test cuts need to have normalized
    capacity at least their smaller side. -/
theorem bound (vs : List V) (ts : List T) (es : List E) (js : List (E ⊕ I))
    (target : Cut V R) (test : I → Cut V R) (K H A phi b : R)
    (c : E → R) (src dst : E → V)
    (j : T → E → R) (L : R → R) (p : T → E ⊕ I → R)
    (base : E → R) (lam load r : T → E → R) (P : T → (V → R) → V → R)
    (laws : Weights.LogLaws L) (hK : 1 ≤ K) (scale : 0 ≤ 16 * A * phi)
    (allE : ∀ e, e ∈ es) (nd : es.Nodup) (allV : ∀ v, v ∈ vs) (unique : vs.Nodup)
    (pos : ∀ e, 0 ≤ c e) (st : Normal es c src dst target)
    (si : ∀ i, Normal es c src dst (test i))
    (cover : Covers vs target test K)
    (run : Game.Run ts es js K L (Game.tests test (shares c src dst)) p base lam load r)
    (moment : ∀ t, total es (fun e => lam t e * (load t e * load t e)) ≤ 1)
    (edge : ∀ t e, mag (j t e) ≤ c e * load t e)
    (pt : ∀ t v, mag (divergence es src dst (j t) v) ≤ 1)
    (data : ∀ t v, divergence es src dst (j t) v =
      indicator target.side v - P t (indicator target.side) v)
    (shift : ∀ t, Shift (P t)) (gap : ∀ t, Gap vs (P t))
    (large : ∀ i, total (test i).side (fun _ => (1:R)) ≤ capacity es c src dst (test i) ∨
      total vs (fun _ => (1:R)) - total (test i).side (fun _ => (1:R)) ≤ capacity es c src dst (test i))
    (bpos : 0 < b) (side : b ≤ total target.side (fun _ => (1:R)))
    (other : b ≤ total vs (fun _ => (1:R)) - total target.side (fun _ => (1:R)))
    (rel : H * capacity es c src dst target = 2 * A * phi * b) :
    H ≤ 8528 * A * phi := by
  have graph := concrete vs es target test c src dst allV unique pos st si
  refine Game.bound vs ts es js target test K H A phi c (shares c src dst)
    (divergence es src dst) j L p base lam load r laws hK scale allE nd cover graph run
    moment edge ?_ ?_
  · intro t i
    exact test_bound vs es (test i) c src dst _ allV unique (si i)
      (graph.balanced (j t)) (pt t) (large i)
  · intro t
    let n := total vs (fun _ => (1:R))
    let m := total target.side (fun _ => (1:R)) * n⁻¹
    have hn : 0 < n := by unfold n; grind
    have mean : m * n = total target.side (fun _ => (1:R)) := by
      unfold m
      rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hn), Semiring.mul_one]
    exact fast_bound vs es target c src dst _ (P t) H A phi b m allV unique st
      (graph.balanced (j t)) (data t) (shift t) (gap t) mean bpos side other rel scale

end UniformCut.Fast
