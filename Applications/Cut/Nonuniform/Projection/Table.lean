import Applications.Cut.Nonuniform.Projection.Distance

/-! Each traversal can place its output on either side of the input.
This allows repeated projections and one shared distance matrix. -/
namespace SC.Project
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w p q r i t : ℕ} {s a b : Scores.State} {v : Fin n → Fin m → ℚ}
    {e : Fin m → Bool} {x y : Fin n}

open GramRAM (Low slots table_spec)

theorem InputAt.frame (h : InputAt s w p v) (low : Low s a) (mem : UnchangedOutside s a r i)
    (sep : p+m*n ≤ r ∨ r+i ≤ p) : InputAt a w p v :=
  ⟨(low 1 (by decide)).trans h.one,(low 2 (by decide)).trans h.dim,
    (low 3 (by decide)).trans h.len,(low 4 (by decide)).trans h.src,h.fn,h.fm,mem.array h.mat sep⟩

theorem TapeAt.frame (h : TapeAt s w q e) (low : Low s a) (mem : UnchangedOutside s a r i)
    (sep : q+m ≤ r ∨ r+i ≤ q) : TapeAt a w q e :=
  ⟨(low 5 (by decide)).trans h.bits,(low 7 (by decide)).trans h.unit,h.fit,
    fun u => (mem _ (by omega)).trans (h.cell u)⟩

def project : Block := (slots 2 6).program (total signed)
def measure : Block := (slots 8 9).program (total square)

def projCost (n m : ℕ) := 1+(n*(1+(1+(m*(10+2+2)+2))+3+2)+2)
def distCost (n m : ℕ) := 1+(n*n*(1+(1+(m*(11+2+2)+2))+3+2)+2)

theorem project_spec (h : InputAt s w p v) (g : TapeAt s w q e)
    (dst : s.regs 6 = .inl r) (fit : r+n < 2^w)
    (sep : p+m*n ≤ r ∨ r+n ≤ p) (free : q+m ≤ r ∨ r+n ≤ q) :
    ∃ a, Exec w project s a (projCost n m) ∧ Low s a ∧ UnchangedOutside s a r n ∧
      ArrayAt a w r (projection v e) := by
  apply table_spec (by decide) h.one h.dim dst fit (by decide)
  intro x a low idx rest
  exact projection_spec (h.frame low rest (by omega)) (g.frame low rest (by omega)) idx

theorem measure_spec (h : InputAt s w p v) (len : s.regs 8 = .inl (n*n))
    (dst : s.regs 9 = .inl r) (fit : r+n*n < 2^w)
    (sep : p+m*n ≤ r ∨ r+n*n ≤ p) :
    ∃ a, Exec w measure s a (distCost n m) ∧ Low s a ∧ UnchangedOutside s a r (n*n) ∧
      ArrayAt a w r (flat (Matrix.of (distances v))) := by
  apply table_spec (by decide) h.one len dst fit (by decide)
  intro u a low idx rest
  exact distance_spec (h.frame low rest (by omega)) u idx (by omega)

end SC.Project
