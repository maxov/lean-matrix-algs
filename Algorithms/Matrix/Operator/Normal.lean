import Algorithms.Matrix.Operator.Theory.Normal
import Algorithms.Matrix.Operator.Plans

/-! Build a shifted weighted normal plan with a shared forward and reverse
representation. The caller proves storage equality. Identifying the reverse
action with a transpose remains a separate mathematical obligation. -/
namespace MatrixAlgorithms
noncomputable section

namespace Operator
abbrev Shifted (F : Shape) (m n : ℕ) :=
  Sandwich F Diag m n × (ℝ × PLift (m = n))

def weightedNormal {F : Shape} (A : Plan F) (B : Plan (fun m n => F n m))
    (same : ∀ {m n} (a : F m n), B.cells a = A.cells a) : Plan (Shifted F) :=
  (A.sandwich diagonal.plan B same).shift

def weights {F : Shape} {m n : ℕ} (a : F m n) (d : Vec m) (μ : ℝ) : Shifted F n n :=
  (⟨rfl,m,a,⟨rfl,d⟩⟩,μ,⟨rfl⟩)

end Operator

end
end MatrixAlgorithms
