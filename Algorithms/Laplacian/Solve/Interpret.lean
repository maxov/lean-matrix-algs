import Algorithms.Laplacian.Solve.Verified
import Algorithms.Laplacian.Solve.Theory.Pseudoinverse

/-! Translate the energy guarantee to the centered Moore–Penrose solution. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur
open RAMLib RAMLib.Algebraic RAMLib.Online Matrix MatrixAlgorithms.Operator
open Laplacian (Encodes ldlt Sandwich)
noncomputable section
variable {n m r k w : ℕ} {G : Graph n m} {b : Vec n}
    {src : Online.Source} {δ η ε : ℝ} {hr : 0 < r} {plan : Plan}
    {code : Flat.Block 24} {ret : Reg} {x : Flat.State 24} {a : Flat.Exit 24}

def Energy (G : Graph n m) (x : Vec n) (ε : ℝ) (w : ℕ) (a : Flat.Exit 24) :=
  ∃ y : Vec n, Returns w a (vectorEnc.encode (List.ofFn y)) ∧
    G.seminorm (y-x) ≤ ε * G.seminorm x

theorem as_inverse {p : ℕ} (conn : G.PositiveConnected) (hn : 0 < n) (sum : ∑ i, b i = 0)
    (h : Verified G hr src k η δ plan code ret 4 x (SolveRep G b p src.width)
      (HasAnswer n src.width) (GoodAnswer G b ε src.width)) :
    Verified G hr src k η δ plan code ret 4 x (SolveRep G b p src.width)
      (HasAnswer n src.width) (Energy G (Graph.pinv conn hn *ᵥ b) ε src.width) := by
  refine ⟨h.accuracy,h.execution,h.fallback,h.defaultValid,h.wellFormed,?_⟩
  intro z a rep good
  obtain ⟨y,out,ok⟩ := h.success z a rep good
  exact ⟨y,out,ok _ (Graph.pinv_solution conn hn sum).1⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
