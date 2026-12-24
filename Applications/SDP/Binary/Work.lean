import Applications.SDP.Binary.Model
import Algorithms.Solvers.SDP.Binary.Maximize

/-! Binary cost of constructing the SDPs for MaxCut and theta, invoking
the rational optimizer, and reconstructing a dense certificate. -/
namespace MatrixAlgorithms.SDP.GraphBinary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM Binary MatrixAlgorithms.Rational.Binary
open scoped RatTable

section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {T : α → RatTable} {n i j k : α → ℕ}
  {ε : α → ℚ} {A : ∀ a, Block (n a) ℚ}

@[local fun_prop] private theorem free_polyTime (cut : Bool)
    (hT : ComputableInPolyTime T e RatTable.enc)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => free cut (T a) (i a) (j a)) e encBool := by
  cases cut <;> polytime [free]

@[local fun_prop] private theorem coeff_polyTime (cut : Bool)
    (hT : ComputableInPolyTime T e RatTable.enc)
    (hk : ComputableInPolyTime k e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => coeff cut (T a) (k a) (i a) (j a)) e encRat := by
  polytime [coeff]

@[local fun_prop] private theorem box_polyTime :
    ComputableInPolyTime box encUnary (encList encData) := by
  polytime [box, Pattern.cap, encData, scalar, tab]

@[local fun_prop] private theorem core_polyTime (cut : Bool)
    (hT : ComputableInPolyTime T e RatTable.enc) :
    ComputableInPolyTime (fun a => core cut (T a)) e (encList encData) := by
  polytime [core, encData, tab]

@[local fun_prop] private theorem thetaBlocks_polyTime :
    ComputableInPolyTime thetaBlocks RatTable.enc (encList encData) := by
  polytime [thetaBlocks, encData, scalar, tab, sumQ]

private theorem score_polyTime (cut : Bool)
    (hT : ComputableInPolyTime T e RatTable.enc) :
    ComputableInPolyTime (fun a => score cut (T a)) e (encList encRat) := by
  polytime [score, sumQ]

private theorem matrix_polyTime (cut : Bool) {x : α → List ℚ}
    (hT : ComputableInPolyTime T e RatTable.enc)
    (hx : ComputableInPolyTime x e (encList encRat)) :
    ComputableInPolyTime (fun a => matrix cut (T a) (x a)) e RatTable.enc := by
  polytime [matrix]

private theorem fill_polyTime :
    ComputableInPolyTime fill RatTable.enc RatTable.enc := by
  polytime [fill, sumQ]

private theorem radius_polyTime (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a => Pattern.cap (n a) ^ 2) e encRat := by
  simp only [pow_two, Pattern.cap]
  polytime

private theorem vertices_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc) :
    ComputableInPolyTime n e encUnary := by
  change ComputableInPolyTime (fun a => (RowTable.ofMatrix (A a)).numRows) e encUnary
  polytime

/-- Uniformly compute a rational correlation matrix for the weighted cut relaxation. -/
theorem maxCut_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hε : ComputableInPolyTime ε e encRat) :
    ComputableInPolyTime (fun a => (MaxCut.solve (A a) (ε a)).map RowTable.ofMatrix)
      e (encSilentOption RatTable.enc) := by
  have hn := vertices_polyTime hA
  have hL : ComputableInPolyTime (fun a => blocks (MaxCut.pattern (n a)).core)
      e (encList encData) :=
    (core_polyTime true hA).of_enc_eq fun a => congrArg _ (core_eq true (A a)).symm
  have hc : ComputableInPolyTime (fun a => List.ofFn (MaxCut.objective (A a)).2)
      e (encList encRat) :=
    (score_polyTime true hA).of_enc_eq fun a => congrArg _ (score_cut_eq (A a)).symm
  have hm := maximize_polyTime (d := fun a => n a * n a) (L := fun a => (MaxCut.pattern (n a)).core)
    (c := fun a => (MaxCut.objective (A a)).2) (by polytime) hL hc (radius_polyTime hn)
    (ComputableInPolyTime.rat_div' (.const 1) (weight_polyTime hL)) hε
  have hw := hm.optionMapWithInput (f := fun a => matrix true (RowTable.ofMatrix (A a)))
    (matrix_polyTime true (hA.comp (.fst _ _)) (.snd _ _))
  refine hw.of_enc_eq fun a => ?_
  simp only [MaxCut.solve, Option.map_map, Function.comp_def, matrix_eq, model, ite_true]

/-- Uniformly compute a rational trace-one matrix for theta (trace zero for n = 0). -/
theorem theta_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hε : ComputableInPolyTime ε e encRat) :
    ComputableInPolyTime (fun a => (Theta.solve (A a) (ε a)).map RowTable.ofMatrix)
      e (encSilentOption RatTable.enc) := by
  have hn := vertices_polyTime hA
  have hL : ComputableInPolyTime (fun a => blocks (Theta.system (A a))) e (encList encData) :=
    (thetaBlocks_polyTime.comp hA).of_enc_eq fun a => congrArg _ (thetaBlocks_eq (A a)).symm
  have hc : ComputableInPolyTime (fun a => List.ofFn (Theta.objective (A a)).2)
      e (encList encRat) :=
    (score_polyTime false hA).of_enc_eq fun a => congrArg _ (score_theta_eq (A a)).symm
  have hr : ComputableInPolyTime (fun a => Theta.slack (n a)) e encRat := by
    polytime [Theta.slack, Pattern.cap]
  have hm := maximize_polyTime (d := fun a => n a * n a) (L := fun a => Theta.system (A a))
    (c := fun a => (Theta.objective (A a)).2) (by polytime) hL hc (radius_polyTime hn)
    (ComputableInPolyTime.rat_div' hr (weight_polyTime hL)) hε
  have hw := hm.optionMapWithInput (f := fun a v => fill (matrix false (RowTable.ofMatrix (A a)) v))
    (fill_polyTime.comp (matrix_polyTime false (hA.comp (.fst _ _)) (.snd _ _)))
  refine hw.of_enc_eq fun a => ?_
  simp only [Theta.solve, Option.map_map, Function.comp_def, matrix_eq, fill_eq, model,
    Bool.false_eq_true, ite_false]

end Complexity

abbrev Graph := Σ n : ℕ, Block n ℚ

def raw : Graph ↪ RatTable where
  toFun p := RowTable.ofMatrix p.2
  inj' := by
    rintro ⟨m,A⟩ ⟨n,B⟩ eq
    have em : m = n := congrArg RowTable.numRows eq
    subst n
    have ab : A = B := by
      ext i j
      simpa using congrArg (fun T : RatTable => T.entry i.val j.val) eq
    subst B
    rfl

/-- A square table, including its dimensions, and one binary rational tolerance. -/
def input := encProd (raw.trans RatTable.enc) encRat

theorem graph_polyTime :
    ComputableInPolyTime (fun x : Graph × ℚ => RowTable.ofMatrix x.1.2) input RatTable.enc :=
  (ComputableInPolyTime.fst (raw.trans RatTable.enc) encRat).of_enc_eq fun _ => rfl

theorem encoded_maxCut_polyTime :
    ComputableInPolyTime (fun x : Graph × ℚ => (MaxCut.solve x.1.2 x.2).map RowTable.ofMatrix)
      input (encSilentOption RatTable.enc) :=
  maxCut_polyTime (n := fun x : Graph × ℚ => x.1.1) (A := fun x => x.1.2)
    graph_polyTime (.snd _ _)

theorem encoded_theta_polyTime :
    ComputableInPolyTime (fun x : Graph × ℚ => (Theta.solve x.1.2 x.2).map RowTable.ofMatrix)
      input (encSilentOption RatTable.enc) :=
  theta_polyTime (n := fun x : Graph × ℚ => x.1.1) (A := fun x => x.1.2)
    graph_polyTime (.snd _ _)

end MatrixAlgorithms.SDP.GraphBinary
