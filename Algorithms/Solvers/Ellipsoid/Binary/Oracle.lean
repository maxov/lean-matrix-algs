import Algorithms.Solvers.Ellipsoid.Binary.Solve

/-! Composing a polynomial-time ellipsoid oracle with parameter computations.
A query vector is a separate input to its transducer. For arbitrary input
lengths, read the advertised dimension with zero padding and truncation. -/
namespace MatrixAlgorithms.Ellipsoid.Binary

open Turing.MultiTapeTM Mathlib.Tactic.Matrix

variable {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool} {d : α → ℕ}
  {oracle : ∀ x, Oracle (d x)}

/-- Reuse an oracle with instances computed by another transducer. -/
theorem OraclePolyTime.comp (ho : OraclePolyTime oracle enc)
    {g : β → α} (hg : ComputableInPolyTime g enc' enc) :
    OraclePolyTime (d := fun x => d (g x)) (fun x => oracle (g x)) enc' := by
  obtain ⟨q,hq,h⟩ := ho
  exact ⟨fun x => q (g x), hq.comp ((hg.comp (ComputableInPolyTime.fst enc' (encList encRat))).prod
    (ComputableInPolyTime.snd enc' (encList encRat))), fun x => h _⟩

/-- Apply an oracle to a computed vector. -/
theorem OraclePolyTime.apply (ho : OraclePolyTime oracle enc)
    {v : ∀ x, Fin (d x) → ℚ} (hv : ComputableInPolyTime (fun x => List.ofFn (v x))
      enc (encList encRat)) :
    ComputableInPolyTime (fun x => (oracle x (v x)).map List.ofFn)
      enc (encSilentOption (encList encRat)) := by
  obtain ⟨q,hq,h⟩ := ho
  exact (hq.comp (ComputableInPolyTime.id'.prod hv)).of_enc_eq fun x =>
    congrArg _ (h x (v x)).symm

/-- The canonical vector read from a query tape. -/
def argument (d : α → ℕ) (p : α × List ℚ) : Fin (d p.1) → ℚ := ofList (d p.1) p.2

theorem argument_polyTime (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun p => List.ofFn (argument d p))
      (encProd enc (encList encRat)) (encList encRat) := by
  have h : ComputableInPolyTime
      (fun p : α × List ℚ => (List.range (d p.1)).map fun i => p.2.getD i 0)
      (encProd enc (encList encRat)) (encList encRat) := by polytime
  refine h.of_enc_eq fun p => congrArg _ ?_
  rw [List.map_range_eq_ofFn]
  exact congrArg List.ofFn (funext (ofList_apply _ _))

/-- Export a joint algorithm on the instance and a vector as a query interface. -/
theorem OraclePolyTime.of_argument
    (h : ComputableInPolyTime (fun p : α × List ℚ =>
      (oracle p.1 (argument d p)).map List.ofFn)
      (encProd enc (encList encRat)) (encSilentOption (encList encRat))) :
    OraclePolyTime oracle enc := by
  refine ⟨fun x v => (oracle x (argument d (x,v))).map List.ofFn, h, ?_⟩
  intro x v
  have he : argument d (x, List.ofFn v) = v := by
    ext i
    simp [argument, ofList_apply, List.getD_eq_getElem?_getD]
  simp only [he]

end MatrixAlgorithms.Ellipsoid.Binary
