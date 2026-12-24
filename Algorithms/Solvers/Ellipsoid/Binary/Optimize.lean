import Algorithms.Solvers.Ellipsoid.Binary.Oracle
import Algorithms.Solvers.Ellipsoid.Theory.Optimize
import Algorithms.Solvers.Ellipsoid.Binary.Search

/-! Linear optimization by a uniform binary machine. In addition to the
ellipsoid factor, the search retains one accepted center. Its storage
is bounded by the budget for the states on the same trajectory. -/
namespace MatrixAlgorithms.Ellipsoid.Binary

open Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
variable {d : ℕ} {q : Query} {oracle : Oracle d}

private def record (e : State d) (best : Option (Fin d → ℚ)) : Search :=
  (best.map List.ofFn, pack false e)

private theorem select_eq (p : Fin d → ℚ) (best : Option (Fin d → ℚ)) (x : Fin d → ℚ) :
    select (List.ofFn p) (best.map List.ofFn) (List.ofFn x) =
      (improve p best x).map List.ofFn := by
  cases best with
  | none => rfl
  | some y =>
    simp only [select, improve, Option.map_some, Option.elim_some, dot_ofFn]
    split <;> rfl

private theorem step_eq (hq : ∀ z, q (List.ofFn z) = (oracle z).map List.ofFn)
    (p : Fin d → ℚ) (e : State d) (best : Option (Fin d → ℚ)) :
    searchStep q (List.ofFn p) (record e best) =
    match oracle e.center with
    | none => record (e.step (-p)) (improve p best e.center)
    | some a => record (e.step a) best := by
  have hn : (List.ofFn p).map Neg.neg = List.ofFn (-p) := by rw [List.map_ofFn]; rfl
  have he : (record e best).2.2.1 = List.ofFn e.center := rfl
  simp only [searchStep, he, hq, hn]
  cases oracle e.center with
  | none => exact Prod.ext (select_eq _ _ _) (update_eq _ _)
  | some a => exact Prod.ext rfl (update_eq _ _)

private theorem optimizeFrom_eq (hq : ∀ z, q (List.ofFn z) = (oracle z).map List.ofFn)
    (p : Fin d → ℚ) (N : ℕ) (e : State d) (best : Option (Fin d → ℚ)) :
    ((searchStep q (List.ofFn p))^[N] (record e best)).1 =
      (optimizeFrom oracle p N e best).map List.ofFn := by
  induction N generalizing e best with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, step_eq hq, optimizeFrom]
    cases oracle e.center <;> exact ih _ _

private def budget (R : ℚ) (d N : ℕ) := stateBits d (entryBits R d (radix d) N)

private theorem improve_size {N i : ℕ} {R : ℚ} {e : State d} {best : Option (Fin d → ℚ)}
    (p : Fin d → ℚ) (hb : e.Bounded R i) (hi : i ≤ N)
    (h : (encSilentOption (encList encRat) (best.map List.ofFn)).length ≤ budget R d N + 1) :
    (encSilentOption (encList encRat) ((improve p best e.center).map List.ofFn)).length ≤
      budget R d N + 1 := by
  rw [← select_eq]
  rcases select_cases (List.ofFn p) (best.map List.ofFn) (List.ofFn e.center) with eq | eq
  · rwa [eq]
  rw [eq, encSilentOption_some, List.length_cons]
  have he := length_bounded_pack false hb hi
  rw [encData, pack, length_encProd, length_encProd] at he
  dsimp only at he
  unfold budget
  omega

private theorem search_size (hq : ∀ z, q (List.ofFn z) = (oracle z).map List.ofFn)
    (R : ℚ) (p : Fin d → ℚ) {i N : ℕ} (hi : i ≤ N) :
    (encSearch ((searchStep q (List.ofFn p))^[i] (none, start d R))).length ≤
      2 * (budget R d N + 1) + 1 + budget R d N := by
  have inv : ∃ (e : State d) (best : Option (Fin d → ℚ)), e.Bounded R i ∧
      (encSilentOption (encList encRat) (best.map List.ofFn)).length ≤ budget R d N + 1 ∧
      (searchStep q (List.ofFn p))^[i] (none, start d R) = record e best := by
    induction i with
    | zero =>
      rw [start_eq]
      exact ⟨initial d R, none, initial_bounded _ _, Nat.zero_le _, rfl⟩
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨e,best,hb,hs,he⟩ := ih hi'
      rw [Function.iterate_succ_apply', he, step_eq hq]
      cases oracle e.center with
      | none => exact ⟨_, _, hb.step (-p), improve_size p hb hi' hs, rfl⟩
      | some a => exact ⟨_, best, hb.step a, hs, rfl⟩
  obtain ⟨e,best,hb,hs,he⟩ := inv
  rw [he, encSearch, record, length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _) (length_bounded_pack false hb hi)

section Complexity
variable {α : Type} {enc : α ↪ List Bool} {d N b : α → ℕ}
    {R : α → ℚ} {oracle : ∀ x, Oracle (d x)} {p : ∀ x, Fin (d x) → ℚ}

/-- Uniform polynomial time and workspace with a computed objective and paid
oracle. The cost includes comparisons and copies of the best accepted point. -/
theorem optimize_polyTime
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime (fun x => List.ofFn (p x)) enc (encList encRat))
    (hR : ComputableInPolyTime R enc encRat)
    (hN : ComputableInPolyTime N enc encUnary)
    (ho : OraclePolyTime oracle enc) :
    ComputableInPolyTime (fun x => (optimize (oracle x) (p x) (R x) (N x)).map List.ofFn)
      enc (encSilentOption (encList encRat)) := by
  obtain ⟨q,hq,h⟩ := ho
  have hL : PolyBounded (fun x => (enc x).length) (fun x => radix (d x)) := by
    have := hd.polyBounded
    unfold radix mesh denominator
    growth_poly
  have hB : PolyBounded (fun x => (enc x).length) (fun x => budget (R x) (d x) (N x)) :=
    poly_stateBits hd hN hR hL
  have loop := ComputableInPolyTime.iterateWith
    (par := fun x : α => x) (step := fun x => searchStep (q x) (List.ofFn (p x)))
    (init := fun x => (none, start (d x) (R x))) (encState := encSearch)
    .id' hN ((ComputableInPolyTime.const none).prod (start_polyTime hd hR))
    (searchStep_polyTime (q := q) (p := fun x => List.ofFn (p x)) hq hp)
    (bound := fun x => 2 * (budget (R x) (d x) (N x) + 1) + 1 + budget (R x) (d x) (N x))
    ((((PolyBounded.const 2).mul (hB.add (.const 1))).add (.const 1)).add hB)
    (fun x _ hi => search_size (h x) (R x) (p x) hi)
  refine ((ComputableInPolyTime.fst (encSilentOption (encList encRat)) encData).comp loop).of_enc_eq fun x => ?_
  simp only [Function.comp_apply, start_eq]
  exact congrArg (encSilentOption (encList encRat))
    (optimizeFrom_eq (h x) (p x) (N x) (initial (d x) (R x)) none).symm

/-- Optimization at the prescribed geometric budget. -/
theorem optimize_iterations_polyTime
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime (fun x => List.ofFn (p x)) enc (encList encRat))
    (hR : ComputableInPolyTime R enc encRat)
    (hb : ComputableInPolyTime b enc encUnary)
    (ho : OraclePolyTime oracle enc) :
    ComputableInPolyTime
      (fun x => (optimize (oracle x) (p x) (R x) (iterations (d x) (b x))).map List.ofFn)
      enc (encSilentOption (encList encRat)) :=
  optimize_polyTime hd hp hR (iterations_polyTime hd hb) ho

/-- An arbitrary objective is supplied as a query input. The resulting
optimizer can itself be used inside a polynomial-time separation routine. -/
theorem OraclePolyTime.optimize (ho : OraclePolyTime oracle enc)
    (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encRat)
    (hN : ComputableInPolyTime N enc encUnary) :
    OraclePolyTime (d := d)
      (fun x v => Ellipsoid.optimize (oracle x) v (R x) (N x)) enc := by
  have hfst := ComputableInPolyTime.fst enc (encList encRat)
  apply OraclePolyTime.of_argument
  exact optimize_polyTime (p := argument d) (hd.comp hfst) (argument_polyTime hd)
    (hR.comp hfst) (hN.comp hfst) (ho.comp hfst)

end Complexity

end MatrixAlgorithms.Ellipsoid.Binary
