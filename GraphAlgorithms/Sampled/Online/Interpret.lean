import GraphAlgorithms.Sampled.Online.Radix
import GraphAlgorithms.Sampled.Radix.Paper
import AlgorithmMath.Graph.Refinement.Pseudoinverse

/-! Read the results as the matrices and vectors of the paper. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur
open RAMLib RAMLib.Algebraic RAMLib.Online Matrix MatrixAlgorithms.Operator
open Laplacian (Encodes ldlt Sandwich)
noncomputable section
variable {n m r k w : ℕ} {G : Graph n m} {b : Vec n}
    {src : Online.Source} {δ η ε : ℝ} {hr : 0 < r} {plan : Plan}
    {code : Flat.Block 24} {ret : Reg} {x : Flat.State 24} {a : Flat.Exit 24}

def Reads (w : ℕ) (a : Flat.Exit 24) (F : Raw n n) (C : Mat n) :=
  Returns w a (resultEnc.encode ⟨n,F⟩) ∧ Encodes F C

theorem reads_unique {F H : Raw n n} {C D : Mat n} (h : Reads w a F C) (g : Reads w a H D) :
    C = D := by
  obtain ⟨p,p₁,_,_,m₁,_⟩ := h.1
  obtain ⟨q,p₂,_,_,m₂,_⟩ := g.1
  cases Sum.inl.inj (p₁.symm.trans p₂)
  have len : (resultEnc.encode ⟨n,F⟩).length = (resultEnc.encode ⟨n,H⟩).length := by
    change (cellsEnc.encode (cells F.ops F.pivot)).length =
      (cellsEnc.encode (cells H.ops H.pivot)).length
    rw [MatrixAlgorithms.Operator.cells_encode,MatrixAlgorithms.Operator.cells_encode,
      List.length_cons,List.length_cons,cells_length,
      cells_length,← entries_returned h.1,← entries_returned g.1]
  have eq := resultEnc.injective (List.ext_getElem len
    (fun i hi hj => (m₁ i hi).symm.trans (m₂ i hj)))
  have same : F = H := eq_of_heq (Sigma.mk.inj eq).2
  subst H
  have inj : Function.Injective Cᵀ.mulVecLin := by
    intro u v e
    exact (h.2.inverse u).symm.trans
      ((congrArg (MatrixAlgorithms.SparseFactor.run (transposed F.ops)) e).trans (h.2.inverse v))
  apply Matrix.transpose_injective
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨u,e⟩ := LinearMap.surjective_of_injective inj (Dᵀ *ᵥ v)
  change Cᵀ *ᵥ u = _ at e
  have uv := h.2.inverse u
  rw [e,g.2.inverse] at uv
  exact uv.symm ▸ e

open Classical in
def triSize (n w : ℕ) (a : Flat.Exit 24) :=
  if h : ∃ C : Mat n, ∃ F, Reads w a F C then nnz h.choose else 0

theorem reads_size {F : Raw n n} {C : Mat n} (h : Reads w a F C) :
    triSize n w a = nnz C := by
  have e : ∃ D : Mat n, ∃ H, Reads w a H D := ⟨C,F,h⟩
  obtain ⟨_,g⟩ := e.choose_spec
  rw [triSize,dite_eq_left e,reads_unique g h]

def Decomposition (n w : ℕ) (a : Flat.Exit 24) (A : Mat n) :=
  ∃ (F : Raw n n) (C : Mat n) (σ : Equiv.Perm (Fin n)) (L : Mat n) (d : Vec n), Reads w a F C ∧
    (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ i, 0 ≤ d i) ∧
    nnz L = triSize n w a ∧ Radix.permuted σ L d = A ∧ ldlt F C = A

theorem decompose {F : Raw n n} {C : Mat n} (h : Reads w a F C) :
    Decomposition n w a (ldlt F C) := by
  obtain ⟨σ,L,d,unit,tri,nn,size,e⟩ := Radix.permutation h.2
  exact ⟨F,C,σ,L,d,h,unit,tri,nn,size.trans (reads_size h).symm,e,rfl⟩

def Triangular (n w : ℕ) (a : Flat.Exit 24) := ∃ A, Decomposition n w a A
def Approx (G : Graph n m) (η : ℝ) (w : ℕ) (a : Flat.Exit 24) :=
  ∃ A, Decomposition n w a A ∧ Sandwich G η A

theorem blank_reads (h : Fallback.Fits src n) :
    Reads src.width (Fallback.out src n 0) (Fallback.blank n) 1 := by
  refine ⟨Fallback.factor h,⟨⟨Equiv.refl _,?_,?_⟩,fun _ => le_rfl,?_⟩⟩
  · simp
  · intro i j lt
    exact Matrix.one_apply_ne (ne_of_lt lt)
  intro x
  rw [transpose_one,one_mulVec]
  rfl

theorem triangular_mean (h : Execution G hr src k δ plan code ret x (FactorRep src.width))
    (t : ℕ) : (Online.run (machine src code ret) t x).expectReal
      (observed fun a => (triSize n src.width a : ℝ)) ≤ ↑(n + meanBound n m r) := by
  refine (h.completed (fun z => ↑(n+z.1.draws)) _ (by intro; positivity) ?_ t).trans ?_
  · rintro z a ⟨F,_,⟨C,enc,le⟩,out⟩
    rw [reads_size (F := F) (C := C) ⟨out,enc⟩]
    exact_mod_cast le
  simp only [Nat.cast_add,joint_add,joint_const]
  exact add_le_add le_rfl (mean_draws G hr)

theorem as_matrices (h : Verified G hr src k η δ plan code ret 0 x (FactorRep src.width)
    (HasFactor n src.width) (GoodFactor G η src.width)) :
    Verified G hr src k η δ plan code ret 0 x (FactorRep src.width)
      (Triangular n src.width) (Approx G η src.width) := by
  refine ⟨h.accuracy,h.execution,h.fallback,⟨_,decompose (blank_reads h.fallback)⟩,?_,?_⟩
  · rintro z a ⟨F,_,⟨C,enc,_⟩,out⟩
    exact ⟨_,decompose (F := F) (C := C) ⟨out,enc⟩⟩
  rintro z a ⟨F,rep,⟨C,enc,_⟩,out⟩ good
  exact ⟨_,decompose (F := F) (C := C) ⟨out,enc⟩,
    Laplacian.matrix_bound G enc (Laplacian.factor_approx G rep good)⟩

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
