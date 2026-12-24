import Algorithms.Solvers.Ellipsoid.Binary.Size
import Algorithms.Solvers.Ellipsoid.Theory.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-! Binary complexity of the rational ellipsoid method. All dimensions share
one machine. Its polynomial time and workspace include all oracle calls,
all state transitions and the optional vector output. -/
namespace MatrixAlgorithms.Ellipsoid.Binary

open Turing.MultiTapeTM
variable {d : ℕ}

/-- At each tick, including those after acceptance, the stored entries have
undergone at most one rounded cut per elapsed tick. -/
theorem reachable {q : Query} {oracle : Oracle d}
    (hq : ∀ z, q (List.ofFn z) = (oracle z).map List.ofFn) (R : ℚ) (i : ℕ) :
    ∃ (done : Bool) (e : State d) (k : ℕ), k ≤ i ∧ e.Bounded R k ∧
      (advance q)^[i] (start d R) = pack done e := by
  induction i with
  | zero => exact ⟨false, initial d R, 0, le_rfl, initial_bounded _ _, start_eq _ _⟩
  | succ i ih =>
    obtain ⟨done,e,k,hk,hb,he⟩ := ih
    rw [Function.iterate_succ_apply', he]
    cases done
    · rw [advance_active hq]
      cases oracle e.center with
      | none => exact ⟨true, e, k, hk.step, hb, rfl⟩
      | some a => exact ⟨false, e.step a, k+1, Nat.succ_le_succ hk, hb.step _, rfl⟩
    · exact ⟨true, e, k, hk.step, hb, advance_done _ _⟩

theorem length_bounded_pack {R : ℚ} {e : State d} {k N : ℕ}
    (done : Bool) (hb : e.Bounded R k) (hk : k ≤ N) :
    (encData (pack done e)).length ≤ stateBits d (entryBits R d (radix d) N) :=
  length_pack_le done e _
    (fun j => length_entry_le hk (hb.1 j).1 (hb.1 j).2)
    (fun j l => length_entry_le hk (hb.2 j l).1 (hb.2 j l).2)

theorem length_iterate_le {q : Query} {oracle : Oracle d}
    (hq : ∀ z, q (List.ofFn z) = (oracle z).map List.ofFn) (R : ℚ) {i N : ℕ} (hi : i ≤ N) :
    (encData ((advance q)^[i] (start d R))).length ≤ stateBits d (entryBits R d (radix d) N) := by
  obtain ⟨done,e,k,hk,hb,he⟩ := reachable hq R i
  rw [he]
  exact length_bounded_pack done hb (hk.trans hi)

/-- Each coordinate of a returned point has polynomial bit length, including
its sign and reduced denominator. The bound also applies to early acceptance. -/
theorem solve_entry_bits {R : ℚ} {N : ℕ} {oracle : Oracle d} {c : Fin d → ℚ}
    (ok : solve oracle R N = some c) (i : Fin d) :
    (encRat (c i)).length ≤ entryBits R d (radix d) N := by
  obtain ⟨k,hk,h⟩ := solve_bounded ok
  exact length_entry_le hk.le (h i).1 (h i).2

section Complexity

variable {α : Type} {enc : α ↪ List Bool} {d N b : α → ℕ}
    {R : α → ℚ} {oracle : ∀ x, Oracle (d x)}

/-- Uniform implementation of an oracle family. The transducer receives the
instance and the entire rational center, and writes a cut vector or accepts.
Its polynomial bound applies to all lists. Only dimension-correct centers
must agree with the mathematical oracle. -/
def OraclePolyTime (oracle : ∀ x, Oracle (d x)) (enc : α ↪ List Bool) : Prop :=
  ∃ q : α → Query, ComputableInPolyTime (fun p : α × List ℚ => q p.1 p.2)
      (encProd enc (encList encRat)) (encSilentOption (encList encRat)) ∧
    ∀ x z, q x (List.ofFn z) = (oracle x z).map List.ofFn

/-- Polynomial-time implementation of the solver for arbitrary unary budgets.
Neither feasibility nor an interior assumption is needed for the cost bound. -/
theorem solve_polyTime
    (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encRat)
    (hN : ComputableInPolyTime N enc encUnary)
    (ho : OraclePolyTime oracle enc) :
    ComputableInPolyTime (fun x => (solve (oracle x) (R x) (N x)).map List.ofFn)
      enc (encSilentOption (encList encRat)) := by
  obtain ⟨q,hq,h⟩ := ho
  have hL : PolyBounded (fun x => (enc x).length) (fun x => radix (d x)) := by
    have := hd.polyBounded
    unfold radix mesh denominator
    growth_poly
  have loop := ComputableInPolyTime.iterateWith
    (par := fun x : α => x) (step := fun x => advance (q x))
    .id' hN (start_polyTime hd hR) (advance_polyTime hq)
    (poly_stateBits hd hN hR hL) (fun x _ hi => length_iterate_le (h x) (R x) hi)
  refine (extract_polyTime.comp loop).of_enc_eq fun x => ?_
  simp only [Function.comp_apply, start_eq, run_eq (h x), solve]

@[fun_prop] theorem iterations_polyTime
    (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => iterations (d x) (b x)) enc encUnary := by
  polytime [iterations]

/-- Polynomial time and workspace at the geometric iteration bound. -/
theorem solve_iterations_polyTime
    (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encRat)
    (hb : ComputableInPolyTime b enc encUnary)
    (ho : OraclePolyTime oracle enc) :
    ComputableInPolyTime
      (fun x => (solve (oracle x) (R x) (iterations (d x) (b x))).map List.ofFn)
      enc (encSilentOption (encList encRat)) :=
  solve_polyTime hd hR (iterations_polyTime hd hb) ho

end Complexity

end MatrixAlgorithms.Ellipsoid.Binary
