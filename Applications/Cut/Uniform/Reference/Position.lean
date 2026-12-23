import Applications.Cut.Uniform.Reference.FirstRequest

/-! Persistent data between turns. A sweep replaces the incumbent mask.
A sketch replaces the weight vector. Scratch prices and the previous
test index are no longer required at this point. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open GraphAlgorithms MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online.Flat
open RAMLib.Algebraic SparseTests PricedState
variable {n m k q w p : ℕ} {T : Type} {s t : Data 25} {y : Exit 25}
    {b : Board n m (Fin q) (Fin k)} {a a' : State n m (Fin q) T}
local notation "R" => Owners.limit n m k
local notation "U" => p+n+COO.width m
local notation "A" => rateBase n m k p

structure Position (p w : ℕ) (s : Data 25) (b : Board n m (Fin q) (Fin k))
    (a : State n m (Fin q) T) : Prop where
  tests : b.is = List.finRange q
  levels : b.ls = List.finRange k
  ne : b.is ≠ []
  space : Owners.ceiling n m k ≤ p
  fit : reserve n m k p < 2^w
  packed : Owners.Packed w (Owners.input b.G b.owner) (view (localReg 1) s)
  incumbent : Holds (view (localReg 1) s) (Owners.limit n m k) (Cut.indicator a.X.val.toFinset)
  weights : Holds (view (localReg 1) s) (p+n+COO.width m+m) (vector a)
  fallback : Holds (view (localReg 1) s) p (Cut.indicator b.F.val.toFinset)
  original : Cslib.GenericRAM.OutputsSlice s.mem (p+n) (Edges.graphEnc.encode ⟨n,m,b.G⟩)
  clipped : Holds (view (localReg 1) s) (p+n+COO.width m) (Numerical.clipped b)

theorem Ready.position (h : Ready p w y b) (fit : reserve n m k p < 2^w) :
    Position p w y.2 b (b.startState h.ne) :=
  ⟨h.tests,h.levels,h.ne,h.space,fit,h.result.packed,h.mask h.ne,h.result.weights,
    h.fallback,h.original,h.clipped⟩

theorem Position.regions (h : Position p w s b a) :
    (R)+n ≤ p ∧ (U)+m+(m+q) ≤ A := by
  have small := count_le b h.tests h.levels
  have pos := List.length_pos_iff.mpr h.ne
  rw [h.tests,List.length_finRange] at pos
  have bound := Owners.reserve n m k (Nat.pos_of_mul_pos_right (pos.trans_le small))
  have pow := Nat.two_pow_pos (Pricing.privateBits n m k)
  exact ⟨bound.trans h.space,by unfold rateBase Pricing.upper Pricing.arena; omega⟩

theorem Position.replace (h : Position p w s b a)
    (num : t.regs 17 = s.regs 17) (coord : t.regs 18 = s.regs 18)
    (same : ∀ j, j < (R) ∨ p ≤ j ∧ j < (U)+m → t.mem j = s.mem j)
    (mask : Holds (view (localReg 1) t) (R) (Cut.indicator a'.X.val.toFinset))
    (wt : Holds (view (localReg 1) t) ((U)+m) (vector a')) : Position p w t b a' := by
  refine ⟨h.tests,h.levels,h.ne,h.space,h.fit,h.packed.keep num coord (fun j hj => same j (.inl hj)),
    mask,wt,?_,?_,?_⟩
  · exact fun i => (same (p+i.val) (.inr (by omega))).trans (h.fallback i)
  · apply Record.keepSlice h.original
    intro j _ hj
    change j < p+n+(b.G.cells ++ [Sum.inl (β := ℝ) n]).length at hj
    rw [List.length_append,GraphAlgorithms.Graph.cells,COO.triples_length] at hj
    change j < (U) at hj
    exact same j (.inr (by omega))
  exact fun i => (same ((U)+i.val) (.inr (by omega))).trans (h.clipped i)

end UniformCut.RAM.Numerical.Board
