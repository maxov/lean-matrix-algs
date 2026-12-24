import Applications.Cut.Nonuniform.Solver.Binary.Round.Tape
import Applications.Cut.Nonuniform.Solver.Binary.Select
import Applications.Cut.Nonuniform.Solver.Binary.Factor.Work

/-! All randomized rounding steps on a supplied flat fair-bit tape. The
result is a rational zero-one indicator in vertex order. These bounds
hold for all tape lengths, including an unused suffix or short reads. -/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

variable {α : Type} {e : α ↪ List Bool} {n m t : α → ℕ}
  {C D G : ∀ a, Fin (n a) → Fin (n a) → ℚ} {l : α → List Bool}

theorem fromBits_polyTime
    (hF : ComputableInPolyTime
      (fun a => RowTable.ofMatrix (Matrix.of (factor (G a)).2)) e RatTable.enc)
    (hC : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc)
    (hD : ComputableInPolyTime (fun a => Table.table (D a)) e RatTable.enc)
    (hm : ComputableInPolyTime m e encUnary) (hl : ComputableInPolyTime l e encBits) :
    ComputableInPolyTime (fun a => List.ofFn fun i =>
      if i ∈ fromBits (G a) (C a) (D a) (Tapes.rows (m a) (tapeLength (G a)) (l a))
      then (1:ℚ) else 0) e (encList encRat) :=
  select_polyTime (C := C) (D := D) (m := m)
    (scores := fun a i => fastSampler (factor (G a)).2
      (unpack (G a) (Tapes.rows (m a) (tapeLength (G a)) (l a) i)))
    hC hD (scoreTape_polyTime hF hm hl)

/-- A single uniform transducer handles an independent tape input. Both
the exact coin budget and the transducer include Gram factorization.
Only symmetry is needed for this complexity result. -/
theorem fromGram_polyTime
    (hG : ComputableInPolyTime (fun a => Table.table (G a)) e RatTable.enc)
    (hs : ∀ a i j, G a i j = G a j i)
    (hC : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc)
    (hD : ComputableInPolyTime (fun a => Table.table (D a)) e RatTable.enc)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun a => (67108864*t a)*tapeLength (G a)) e encUnary ∧
    ComputableInPolyTime (fun x : α × List Bool => List.ofFn fun i =>
      if i ∈ fromBits (G x.1) (C x.1) (D x.1)
        (Tapes.rows (67108864*t x.1) (tapeLength (G x.1)) x.2) then (1:ℚ) else 0)
      (encProd e encBits) (encList encRat) := by
  have hf := factor_polyTime (G := G) hG hs
  have hm : ComputableInPolyTime (fun a => 67108864*t a) e encUnary := by polytime
  have ha := ComputableInPolyTime.fst e encBits
  exact ⟨ComputableInPolyTime.unary_mul' hm (tapeLength_polyTime hf),
    fromBits_polyTime (α := α × List Bool) (n := fun x => n x.1) (e := encProd e encBits)
      (G := fun x => G x.1) (C := fun x => C x.1) (D := fun x => D x.1)
      (m := fun x => 67108864*t x.1) (l := Prod.snd)
      (hf.comp ha) (hC.comp ha) (hD.comp ha) (hm.comp ha)
      (ComputableInPolyTime.snd e encBits)⟩

end SC.Solver
