import Computation.Bits.Rational
import Algorithms.Solvers.Ellipsoid.Theory.Normal
import Algorithms.Solvers.Ellipsoid.Binary.Oracle

/-! Search over candidate normals using an optimizer as a subroutine.
All queries, including normalization of the final vector, have binary costs. -/
namespace MatrixAlgorithms.Ellipsoid.Binary

open MatrixAlgorithms.Rational.Binary Turing.MultiTapeTM
variable {d : ℕ}

private def largest (v : List ℚ) := (v.map (fun x => |x|)).foldl max 0

/-- A zero result uses the all-ones fallback of the mathematical oracle. -/
def unit (v : List ℚ) : List ℚ :=
  let a := largest v
  if a = 0 then List.replicate v.length 1 else v.map (· / a)

/-- Oracle for the unit ball of directions at a query point y. -/
def probe (q : Query) (δ : ℚ) (y : List ℚ) : Query := fun v =>
  if 1 < dot v v then some v else
  (q v).elim none fun z =>
    if 2*δ ≤ dot v (subScaled y 1 z) then none else some (subScaled z 1 y)

@[simp] theorem unit_ofFn (v : Fin d → ℚ) :
    unit (List.ofFn v) = List.ofFn (normalize v) := by
  simp only [unit, largest, List.map_ofFn, Function.comp_def, normalize, maximum, List.length_ofFn]
  split
  · exact List.ext_getElem (by simp) (by simp)
  · rfl

theorem probe_ofFn {q : Query} {opt : Oracle d}
    (hq : ∀ z, q (List.ofFn z) = (opt z).map List.ofFn) (δ : ℚ) (y v : Fin d → ℚ) :
    probe q δ (List.ofFn y) (List.ofFn v) =
      (normalOracle opt δ y v).map List.ofFn := by
  simp only [probe, normalOracle, dot_ofFn, hq]
  split
  · rfl
  cases opt v with
  | none => rfl
  | some z =>
    simp only [Option.map_some, Option.elim_some, subScaled_ofFn, one_smul, dot_ofFn]
    split <;> rfl

section Complexity
variable {α : Type} {enc : α ↪ List Bool} {d N : α → ℕ}
    {opt : ∀ x, Oracle (d x)} {δ : α → ℚ}

attribute [local irreducible] encRat

@[local fun_prop] private theorem largest_polyTime :
    ComputableInPolyTime largest (encList encRat) encRat :=
  ComputableInPolyTime.rat_listMaxD.comp
    (show ComputableInPolyTime (fun v : List ℚ => ((0:ℚ), v.map fun x => |x|))
      (encList encRat) (encProd encRat (encList encRat)) by polytime)

@[fun_prop] theorem maximum_polyTime {v : ∀ x, Fin (d x) → ℚ}
    (hv : ComputableInPolyTime (fun x => List.ofFn (v x)) enc (encList encRat)) :
    ComputableInPolyTime (fun x => Ellipsoid.maximum (v x)) enc encRat := by
  refine (largest_polyTime.comp hv).of_enc_eq fun x => ?_
  simp [largest, Ellipsoid.maximum, List.map_ofFn, Function.comp_def]

@[fun_prop] theorem unit_polyTime :
    ComputableInPolyTime unit (encList encRat) (encList encRat) := by
  polytime [unit]

private theorem probe_polyTime {q : α → Query} {y : α → List ℚ}
    (hq : ComputableInPolyTime (fun a : α × List ℚ => q a.1 a.2)
      (encProd enc (encList encRat)) (encSilentOption (encList encRat)))
    (hδ : ComputableInPolyTime δ enc encRat)
    (hy : ComputableInPolyTime y enc (encList encRat)) :
    ComputableInPolyTime (fun a : α × List ℚ => probe (q a.1) (δ a.1) (y a.1) a.2)
      (encProd enc (encList encRat)) (encSilentOption (encList encRat)) := by
  polytime [probe]

/-- One separation query in the space of possible normals. -/
theorem OraclePolyTime.normalOracle (ho : OraclePolyTime opt enc)
    (hδ : ComputableInPolyTime δ enc encRat) {y : ∀ x, Fin (d x) → ℚ}
    (hy : ComputableInPolyTime (fun x => List.ofFn (y x)) enc (encList encRat)) :
    OraclePolyTime (d := d) (fun x => Ellipsoid.normalOracle (opt x) (δ x) (y x)) enc := by
  obtain ⟨q,hq,h⟩ := ho
  refine ⟨fun x => probe (q x) (δ x) (List.ofFn (y x)), ?_,
    fun x v => probe_ofFn (h x) _ _ v⟩
  exact probe_polyTime (q := q) (y := fun x => List.ofFn (y x)) hq hδ hy

/-- A polynomial optimizer yields a polynomial separator at every computable
precision and unary query budget. The input center is charged separately. -/
theorem OraclePolyTime.separate (ho : OraclePolyTime opt enc)
    (hd : ComputableInPolyTime d enc encUnary)
    (hδ : ComputableInPolyTime δ enc encRat)
    (hN : ComputableInPolyTime N enc encUnary) :
    OraclePolyTime (d := d) (fun x => Ellipsoid.separate (opt x) (δ x) (N x)) enc := by
  have hfst := ComputableInPolyTime.fst enc (encList encRat)
  have hq := (ho.comp hfst).normalOracle (y := argument d) (hδ.comp hfst) (argument_polyTime hd)
  have hsolve := solve_polyTime (hd.comp hfst) (.const 1) (hN.comp hfst) hq
  apply OraclePolyTime.of_argument
  have hm := ComputableInPolyTime.optionMapWithInput (f := fun _ => unit)
    hsolve (unit_polyTime.comp (ComputableInPolyTime.snd _ _))
  refine hm.of_enc_eq fun x => ?_
  simp [Ellipsoid.separate, Function.comp_def]

end Complexity

end MatrixAlgorithms.Ellipsoid.Binary
