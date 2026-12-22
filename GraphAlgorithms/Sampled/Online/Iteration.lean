import GraphAlgorithms.Sampled.Online.Correction
import GraphAlgorithms.Sampled.Online.Sparse

/-! The reference step uses the Moore–Penrose inverse of the sampled
preconditioner. The stored result may differ by a constant vector. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Online Setup
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}
open Matrix MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur Laplacian

def PaperAnswer (G : Graph n m) (b x : Vec n) (ε : ℝ) (w : ℕ) (out : Flat.Exit 24) :=
  ∃ (F : Raw n n) (C B : Mat n) (y : Vec n),
    Encodes F C ∧ Sandwich G (1/2) (ldlt F C) ∧ IsMoorePenrose (ldlt F C) B ∧
    y = Refinement.answer (problem G b (precision ε)) F ∧
    Returns w out (vectorEnc.encode (List.ofFn y)) ∧
    Graph.centering n *ᵥ y = G.paperIteration B b (4*precision ε) ∧
    G.seminorm (y-x) ≤ ε * G.seminorm x

def iterationJob (G : Graph n m) (b : Vec n) (kind : Words.Source) (δ ε : ℝ) (x : Vec n) :=
  let j := solveJob G b kind δ ε x
  {j with accurate := PaperAnswer G b x ε j.src.width}

theorem iteration12 (G : Graph n m) (b : Vec n) (kind : Words.Source)
    (conn : G.PositiveConnected) (hn : 1 < n) (sum : ∑ i, b i = 0)
    (hd : 1 < δ) (ep : 0 < ε) :
    ResultBound G δ (1/2) (iterationJob G b kind δ ε (Graph.pinv conn (by omega) *ᵥ b)) := by
  have h := Setup.solver_spec G b kind hn δ ep
  apply ResultBound.of_verified hn hd (by norm_num) (Radix.vertices_le G (conn.covers hn)) _
    (Setup.query_charges hn m δ ε kind)
  refine ⟨h.accuracy,h.execution,h.fallback,h.defaultValid,h.wellFormed,?_⟩
  rintro z a ⟨F,rep,⟨C,enc⟩,out⟩ good
  have ok := factor_approx G rep good
  refine ⟨F,C,_,_,enc,matrix_bound G enc ok,(half_solve enc ok).inverse conn (by omega),
    rfl,out,centered_answer G b _ sum F,?_⟩
  exact (answer_relative G b (precision ε) ok _ (Graph.pinv_solution conn (by omega) sum).1).trans
    (mul_le_mul_of_nonneg_right (precision_le ep) (Real.sqrt_nonneg _))

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
