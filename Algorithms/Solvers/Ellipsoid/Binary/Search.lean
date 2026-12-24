import Algorithms.Solvers.Ellipsoid.Binary.Solve

/-! One optimization query. A cut rejects the current center. An acceptance
compares it with the best previously accepted center and cuts by the objective. -/
namespace MatrixAlgorithms.Ellipsoid.Binary

open Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary

abbrev Search := Option (List ℚ) × Data
abbrev encSearch := encProd (encSilentOption (encList encRat)) encData

/-- Keep the earlier witness on a tie. -/
def select (p : List ℚ) (best : Option (List ℚ)) (x : List ℚ) : Option (List ℚ) :=
  best.elim (some x) fun y => if dot p y < dot p x then some x else some y

def searchStep (q : Query) (p : List ℚ) (s : Search) : Search :=
  let e := s.2
  (q e.2.1).elim
    (select p s.1 e.2.1, update e (p.map Neg.neg))
    (fun a => (s.1, update e a))

theorem select_cases (p : List ℚ) (best : Option (List ℚ)) (x : List ℚ) :
    select p best x = best ∨ select p best x = some x := by
  cases best with
  | none => exact .inr rfl
  | some y =>
    simp only [select, Option.elim_some]
    split <;> simp

section Complexity
variable {α : Type} {enc : α ↪ List Bool}
attribute [local irreducible] encRat

@[fun_prop] theorem select_polyTime {p x : α → List ℚ} {best : α → Option (List ℚ)}
    (hp : ComputableInPolyTime p enc (encList encRat))
    (hb : ComputableInPolyTime best enc (encSilentOption (encList encRat)))
    (hx : ComputableInPolyTime x enc (encList encRat)) :
    ComputableInPolyTime (fun a => select (p a) (best a) (x a))
      enc (encSilentOption (encList encRat)) := by
  polytime [select]

theorem searchStep_polyTime {q : α → Query} {p : α → List ℚ}
    (hq : ComputableInPolyTime (fun a : α × List ℚ => q a.1 a.2)
      (encProd enc (encList encRat)) (encSilentOption (encList encRat)))
    (hp : ComputableInPolyTime p enc (encList encRat)) :
    ComputableInPolyTime (fun a : α × Search => searchStep (q a.1) (p a.1) a.2)
      (encProd enc encSearch) encSearch := by
  have h : ComputableInPolyTime (fun a : α × Search => q a.1 a.2.2.2.1)
      (encProd enc encSearch) (encSilentOption (encList encRat)) :=
    hq.comp (show ComputableInPolyTime (fun a : α × Search => (a.1, a.2.2.2.1))
      (encProd enc encSearch) (encProd enc (encList encRat)) by polytime)
  polytime [searchStep]

end Complexity

end MatrixAlgorithms.Ellipsoid.Binary
