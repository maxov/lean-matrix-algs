/- The same response supplies the input to the sweep and the price game. -/
import Applications.Cut.Uniform.Routing.Theory.ExactEntropy
import Applications.Cut.Uniform.Network.Theory.Basic
import Applications.Cut.Uniform.Routing.Theory.Slow
import Applications.Cut.Uniform.Network.Theory.Voltages
import Applications.Cut.Uniform.Routing.Theory.Fast
namespace UniformCut
open Std Lean.Grind CutCertificate

structure Walk (V E R : Type) where
  c : E → R
  w : E → R
  tv : E → R
  h : V → R
  alpha : V → R
  beta : V → R
  P : V → V → R

variable {V E R T I : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R] [DecidableEq V]

structure Graph (vs : List V) (es : List E) (src dst : E → V) : Prop where
  allV : ∀ v, v ∈ vs
  allE : ∀ e, e ∈ es
  ndV : vs.Nodup
  ndE : es.Nodup
  loopfree : ∀ e, src e ≠ dst e

structure Parameters (vs : List V) (A ell : R) (L : R → R) : Prop where
  laws : Weights.LogLaws L
  roots : CutEntropy.HasRoots R
  vertices : 0 < total vs (fun _ => (1:R))
  ellpos : 0 < ell
  arch : ExactEntropy.Dyadic R
  entropy : L (total vs (fun _ => (1:R))) ≤ ell
  apos : 0 < A
  factor : 8 * ell ≤ A*A

/-- One walk. Neither a spectral gap nor a moment bound is required here. -/
structure Valid (vs : List V) (es : List E) (src dst : E → V)
    (ell : R) (lam load : E → R) (x : Walk V E R) : Prop where
  capPos : ∀ e, 0 < x.c e
  ratePos : ∀ e, 0 < x.w e
  occupation : ∀ i, 0 < x.h i
  source : ∀ i, 0 ≤ x.beta i
  mass : total vs x.h ≤ 2
  dominates : ∀ i, x.alpha i ≤ 2 * x.beta i
  incidence : Ground.Incidence vs es src dst x.w lam x.h x.alpha x.beta
  rate : ∀ e, x.c e * x.c e * (x.h (src e) + x.h (dst e)) = ell * lam e * x.w e
  loads : ∀ e, x.c e * load e = x.w e * x.tv e
  variation : ∀ e, 2 * x.tv e = total vs (fun v => mag (x.P (dst e) v - x.P (src e) v))
  entry : ∀ i v, 0 < x.P i v
  stochastic : ∀ i, total vs (x.P i) = 1
  equation : Voltages.Resolvent es src dst x.w x.P

variable {vs : List V} {es : List E} {src dst : E → V}
  {A ell : R} {L : R → R} {lam load : E → R} {x : Walk V E R}

theorem priced (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (v : Valid vs es src dst ell lam load x) :
    total es (fun e => lam e * (load e * load e)) ≤ 1 :=
  ExactEntropy.price vs es src dst x.c x.w lam load x.tv x.h x.alpha x.beta ell _
    L x.P Voltages.stop par.laws par.roots par.arch g.ndV g.allV g.loopfree
    v.incidence v.capPos v.ratePos v.occupation v.source v.mass par.ellpos par.entropy
    rfl par.vertices v.rate v.loads v.variation v.entry v.stochastic Voltages.stop_nonneg v.equation

theorem alternative (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (v : Valid vs es src dst ell lam load x) :
    Slow.Found vs es src dst x.c A ∨ Slow.Gap vs (Voltages.applyP vs x.P) :=
  Slow.dichotomy vs es src dst x.c x.w lam x.h x.alpha x.beta A ell _
    g.ndV g.allV (fun e => Preorder.le_of_lt (v.capPos e)) v.incidence
    v.ratePos v.occupation v.rate v.dominates par.apos (Preorder.le_of_lt par.ellpos)
    par.factor (Network.solves vs es src dst x.w x.P g.ndV g.allV v.equation)

variable [DecidableEq E]

/-- Pointwise certificate for every competitor. The only estimates required
    from the randomized part are the gap and the sketch bounds in Game.Run.
    The normalized capacities of earlier rounds are bounded by the final ones. -/
theorem approximation (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (ts : List T) (js : List (E ⊕ I)) (target : Cut V R) (test : I → Cut V R)
    (K H phi b : R) (c base : E → R) (lam load r : T → E → R)
    (p : T → E ⊕ I → R) (walk : T → Walk V E R)
    (hK : 1 ≤ K) (hphi : 0 ≤ phi)
    (pos : ∀ e, 0 ≤ c e) (st : Current.Normal es c src dst target)
    (si : ∀ i, Current.Normal es c src dst (test i))
    (cover : Covers vs target test K)
    (run : Game.Run ts es js K L (Game.tests test (Current.shares c src dst)) p base lam load r)
    (valid : ∀ t, Valid vs es src dst ell (lam t) (load t) (walk t))
    (reuse : ∀ t e, (walk t).c e ≤ c e)
    (gap : ∀ t, Slow.Gap vs (Voltages.applyP vs (walk t).P))
    (large : ∀ i, total (test i).side (fun _ => (1:R)) ≤ Current.capacity es c src dst (test i) ∨
      total vs (fun _ => (1:R)) - total (test i).side (fun _ => (1:R)) ≤ Current.capacity es c src dst (test i))
    (bpos : 0 < b) (side : b ≤ total target.side (fun _ => (1:R)))
    (other : b ≤ total vs (fun _ => (1:R)) - total target.side (fun _ => (1:R)))
    (rel : H * Current.capacity es c src dst target = 2 * A * phi * b) :
    H ≤ 8528 * A * phi := by
  let j := fun t => Voltages.current vs src dst (walk t).w (walk t).P target
  let P := fun t => Voltages.applyP vs (walk t).P
  have scale := OrderedRing.mul_nonneg (show 0 ≤ 16*A by have := par.apos; grind) hphi
  refine Fast.bound vs ts es js target test K H A phi b c src dst j L p base lam load r P
    par.laws hK scale g.allE g.ndE g.allV g.ndV pos st si cover run
    (fun t => priced g par (valid t)) ?_ ?_ ?_ ?_ gap large bpos side other rel
  · intro t
    exact Voltages.final_edge vs src dst _ _ _ _ _ _ target (valid t).capPos (reuse t)
      (valid t).ratePos (valid t).stochastic (valid t).loads (valid t).variation
  · intro t
    exact Voltages.bounded_divergence vs es src dst _ _ target g.ndV g.allV (valid t).equation
      (fun i v => Preorder.le_of_lt ((valid t).entry i v)) (valid t).stochastic
  · intro t
    exact Voltages.identity vs es src dst _ _ target g.ndV g.allV (valid t).equation
  · intro t f a
    exact Voltages.shift vs _ f a (valid t).stochastic

end UniformCut
