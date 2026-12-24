import Computation.Bits.Rational
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Tactic.PolyTime

/-! Repeated minima in a rational list. Every stored cursor is either
zero or a member of the original input, so the sizes of all iterates
are bounded even on malformed tables. -/
namespace SC.Solver.Round
open Turing.MultiTapeTM

def eligible (c : List ℚ) (lo : ℚ) := c.filter fun q => decide (0 < q ∧ lo ≤ q)

def least (v : List ℚ) := v.find? fun q => v.all fun r => decide (q ≤ r)

def advance (c : List ℚ) (state : Option ℚ) :=
  state.elim none fun q => least (eligible c (8*q))

def pick (c : List ℚ) (i : ℕ) := (advance c)^[i+1] (some 0)

def ordered (c : List ℚ) (N : ℕ) :=
  ((List.range N).map fun i => (pick c i).elim 0 id).filter fun q => decide (0 < q)

theorem least_eq {v : List ℚ} {q : ℚ} (h : q ∈ v) (low : ∀ r ∈ v, q ≤ r) :
    least v = some q := by
  unfold least
  cases eq : v.find? (fun a => v.all fun b => decide (a ≤ b)) with
  | none =>
    exact False.elim (List.find?_eq_none.mp eq q h
      (List.all_eq_true.mpr fun r hr => decide_eq_true (low r hr)))
  | some a =>
    have hh := List.find?_some eq
    have ha := List.all_eq_true.mp hh q h
    exact congrArg some (le_antisymm (of_decide_eq_true ha) (low a (List.mem_of_find?_eq_some eq)))

theorem pick_mem (c : List ℚ) (i : ℕ) {q : ℚ} (h : pick c i = some q) : q ∈ c := by
  rw [pick, Function.iterate_succ_apply'] at h
  generalize (advance c)^[i] (some 0) = state at h
  cases state with
  | none => contradiction
  | some a =>
    simp only [advance, Option.elim_some, least, eligible] at h
    have hm := List.mem_of_find?_eq_some h
    exact (List.mem_filter.mp hm).1

section Complexity
attribute [local irreducible] encRat

private theorem advance_polyTime :
    ComputableInPolyTime (fun p : List ℚ × Option ℚ => advance p.1 p.2)
      (encProd (encList encRat) (encSilentOption encRat)) (encSilentOption encRat) := by
  polytime [advance, least, eligible]

private theorem pick_polyTime :
    ComputableInPolyTime (fun p : List ℚ × ℕ => pick p.1 p.2)
      (encProd (encList encRat) encUnary) (encSilentOption encRat) := by
  let e := encProd (encList encRat) encUnary
  refine ComputableInPolyTime.iterateWith (par := Prod.fst) (step := advance)
    (init := fun _ => some 0) (count := fun p => p.2+1)
    (ComputableInPolyTime.fst _ _) (by polytime) (.const _) advance_polyTime
    (bound := fun x => (e x).length + (encRat 0).length + 1)
    ((PolyBounded.self.add (.const _)).add (.const 1)) ?_
  intro x i _
  cases i with
  | zero =>
    rw [Function.iterate_zero_apply, encSilentOption_some, List.length_cons]
    omega
  | succ i =>
    change (encSilentOption encRat (pick x.1 i)).length ≤ _
    cases h : pick x.1 i with
    | none => simp
    | some q =>
      have le := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
        x.1 q (pick_mem _ _ h)
      rw [encSilentOption_some, List.length_cons]
      unfold e
      rw [length_encProd]
      omega

@[fun_prop] theorem pick_comp {α : Type} {e : α ↪ List Bool} {c : α → List ℚ} {i : α → ℕ}
    (hc : ComputableInPolyTime c e (encList encRat)) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => pick (c a) (i a)) e (encSilentOption encRat) :=
  pick_polyTime.comp (hc.prod hi)

@[fun_prop] theorem ordered_polyTime {α : Type} {e : α ↪ List Bool} {c : α → List ℚ} {N : α → ℕ}
    (hc : ComputableInPolyTime c e (encList encRat)) (hn : ComputableInPolyTime N e encUnary) :
    ComputableInPolyTime (fun a => ordered (c a) (N a)) e (encList encRat) := by
  polytime [ordered]

end Complexity
end SC.Solver.Round
