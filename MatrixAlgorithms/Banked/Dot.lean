import MatrixAlgorithms.Banked.Vector
import RealRAM.Layouts

namespace RealRAM.Dot
noncomputable section

def dot (a : PairInput) := dotProduct a.x a.y
def budget (n : ℕ) := 3 + (3 + n * 12)

/-- Starts with a store of zero even on an empty vector. -/
def algorithm (x y out : ℕ) (ne : x ≠ y) (hx : x ≠ out) (hy : y ≠ out) :
    Algorithm (pairLayout x y ne) (scalarLayout out) (GraphOf dot)
      (fun a => budget a.n) (scalarBank out) where
  program := inner x y out false
  correct := by
    intro a s h
    obtain ⟨⟨f,v⟩,tm⟩ := inner_spec s x y out a.x a.y hx hy h.1 h.2.1 h.2.2 false s rfl
    exact ⟨⟨f.frame, _, rfl, v⟩, tm⟩

end
end RealRAM.Dot
