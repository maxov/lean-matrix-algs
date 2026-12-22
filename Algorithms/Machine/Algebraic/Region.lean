module

public import CslibFrontier.Computability.GenericRAM.Algebraic.Structured

/-! Field arrays in a shared address space. The one-past pointer fits
in the word width, so kernels can advance even after the final cell. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
  {r n m p q w : ℕ} {s a : Data (model K less) r} {v : Fin n → K}

structure ArrayAt (s : Data (model K less) r) (w p : ℕ) (v : Fin n → K) : Prop where
  fit : p+n < 2^w
  cell : ∀ i : Fin n, s.mem (p+i.val) = .inr (v i)

theorem ArrayAt.keep (h : ArrayAt s w p v) (mem : a.mem = s.mem) : ArrayAt a w p v :=
  ⟨h.fit, fun i => (congrFun mem _).trans (h.cell i)⟩

/-- Equality off an interval concerns final memory. Use `WritesIn` for
the stricter property covering every intermediate store. -/
def UnchangedOutside (s a : Data (model K less) r) (p n : ℕ) :=
  ∀ i, i < p ∨ p+n ≤ i → a.mem i = s.mem i

theorem UnchangedOutside.array (h : UnchangedOutside s a p m) (d : ArrayAt s w q v)
    (disj : q+n ≤ p ∨ p+m ≤ q) : ArrayAt a w q v :=
  ⟨d.fit,fun i => (h _ (by omega)).trans (d.cell i)⟩

end RAMLib.Algebraic
end
