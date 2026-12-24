import Algorithms.Solvers.Ellipsoid.Theory.Weak
import Algorithms.Solvers.Ellipsoid.Binary.Optimize
import Algorithms.Solvers.Ellipsoid.Binary.Normal
import Algorithms.Solvers.Ellipsoid.Binary.Scale

/-! Uniform polynomial-time transformations between weak oracles. The
last two theorems take the requested precision as a separate binary input
and compute the precision of the supplied oracle. All calls are paid. -/
namespace MatrixAlgorithms.Ellipsoid.Binary
open Turing.MultiTapeTM

attribute [local irreducible] encRat
variable {α : Type} {enc : α ↪ List Bool} {d : α → ℕ}
  {o : ∀ x, Oracle (d x)} {R ε : α → ℚ}

@[fun_prop] theorem sumAbs_polyTime {p : ∀ x, Fin (d x) → ℚ}
    (hp : ComputableInPolyTime (fun x => List.ofFn (p x)) enc (encList encRat)) :
    ComputableInPolyTime (fun x => sumAbs (p x)) enc encRat := by
  have h : ComputableInPolyTime (fun v : List ℚ => (v.map fun q => |q|).sum)
      (encList encRat) encRat := by polytime
  refine (h.comp hp).of_enc_eq fun x => ?_
  simp [sumAbs, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private theorem budget_polyTime {P : α → ℚ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encRat) (hε : ComputableInPolyTime ε enc encRat)
    (hP : ComputableInPolyTime P enc encRat) :
    ComputableInPolyTime (fun x => if d x = 0 then 1 else
      iterations (d x) (scaleBits (max |R x| (ε x)) (ε x / (2 + P x)))) enc encUnary := by
  polytime

/-- The number of calls and the size of the evolving state may depend on
the objective. Both are polynomially bounded in the joint input length. -/
theorem OraclePolyTime.weakOptimize (ho : OraclePolyTime o enc)
    (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encRat) (hε : ComputableInPolyTime ε enc encRat) :
    OraclePolyTime (d := d) (fun x => Ellipsoid.weakOptimize (o x) (R x) (ε x)) enc := by
  have hf := ComputableInPolyTime.fst enc (encList encRat)
  have hb : ComputableInPolyTime (fun x => max |R x| (ε x)) enc encRat := by polytime
  have hp := argument_polyTime hd
  apply OraclePolyTime.of_argument
  exact optimize_polyTime (p := argument d) (hd.comp hf) hp (hb.comp hf)
    (budget_polyTime (hd.comp hf) (hR.comp hf) (hε.comp hf) (sumAbs_polyTime hp)) (ho.comp hf)

/-- The normal search has a single budget for every separation query. -/
theorem OraclePolyTime.weakSeparate (ho : OraclePolyTime o enc)
    (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encRat) (hε : ComputableInPolyTime ε enc encRat) :
    OraclePolyTime (d := d) (fun x => Ellipsoid.weakSeparate (o x) (R x) (ε x)) enc := by
  have hδ : ComputableInPolyTime (fun x => ε x / 6) enc encRat := by polytime
  have hN : ComputableInPolyTime
      (fun x => iterations (d x) (scaleBits (4*(|R x|+ε x)) (ε x))) enc encUnary := by polytime
  exact ho.separate hd hδ hN

variable {family : ∀ x, ℚ → Oracle (d x)}

/-- For every instance and binary tolerance ε, pay for a separator at ε/4
to obtain an optimizer. The objective is an independent query input. -/
theorem weakOptimize_uniform (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encRat)
    (ho : OraclePolyTime (d := fun x : α × ℚ => d x.1) (fun x => family x.1 x.2)
      (encProd enc encRat)) :
    OraclePolyTime (d := fun x : α × ℚ => d x.1)
      (fun x => weakOptimize (family x.1 (x.2/4)) (R x.1) x.2) (encProd enc encRat) := by
  have hf := ComputableInPolyTime.fst enc encRat
  have hs : ComputableInPolyTime (fun x : α × ℚ => (x.1,x.2/4))
      (encProd enc encRat) (encProd enc encRat) := by polytime
  exact (ho.comp hs).weakOptimize (hd.comp hf) (hR.comp hf) (ComputableInPolyTime.snd _ _)

/-- For every instance and binary tolerance ε, pay for an optimizer at ε/6
to obtain a separator. The query point is an independent input. -/
theorem weakSeparate_uniform (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encRat)
    (ho : OraclePolyTime (d := fun x : α × ℚ => d x.1) (fun x => family x.1 x.2)
      (encProd enc encRat)) :
    OraclePolyTime (d := fun x : α × ℚ => d x.1)
      (fun x => weakSeparate (family x.1 (x.2/6)) (R x.1) x.2) (encProd enc encRat) := by
  have hf := ComputableInPolyTime.fst enc encRat
  have hs : ComputableInPolyTime (fun x : α × ℚ => (x.1,x.2/6))
      (encProd enc encRat) (encProd enc encRat) := by polytime
  exact (ho.comp hs).weakSeparate (hd.comp hf) (hR.comp hf) (ComputableInPolyTime.snd _ _)

end MatrixAlgorithms.Ellipsoid.Binary
