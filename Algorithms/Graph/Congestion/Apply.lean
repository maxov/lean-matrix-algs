import Algorithms.Graph.Congestion.Theory.Operator
import Algorithms.Matrix.Sparse.MulVec

/-! Applying the same sampled approximator, or its transpose, to
arbitrary vectors. The instruction counts start with the respective
coordinate table and input vector already encoded and include halt. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

def Multiply {m n z : ℕ} (A : COO m n z) (w : ℕ) (x : Vec n) (y : Vec m) (time : ℕ) :=
  ExecutesSlice (M := real) w (COO.program.program 16)
    (.initList (.inl 0) (COO.enc.encode ⟨⟨m,n,z,A⟩,x⟩))
    (vectorEnc.encode (List.ofFn y)) time

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (ps : List (V → V)) (K : ℝ) (w : ℕ)

structure Evaluates : Prop where
  forward : ∀ d : V → ℝ, ∃ y,
    Multiply (G.operator ps) w (COO.flatten d) y (20*memberships univ ps + 25) ∧
    ∀ r : ℝ, 0 ≤ r → (G.Routes d r → G.Passes ps y r) ∧
      (G.Passes ps y r → G.Routes d (r*K))
  backward : ∀ y : Row ps → ℝ,
    Multiply (G.operator ps).swap w (COO.flatten y)
      (COO.flatten (COO.gatherGroups ps.get (G.factor ps) y))
      (4*Fintype.card V + 16*memberships univ ps + 25)

variable {G ps K w} {b : ℕ}

theorem multiply {m n z : ℕ} (A : COO m n z) (x : Vec n)
    (wide : 8 ≤ w) (room : 3*z+n+m+6 < 2^w) :
    Multiply A w x (A.matrix.mulVec x) (4*m+16*z+25) := by
  let a : COO.Input := ⟨⟨m,n,z,A⟩,x⟩
  have fit : COO.size a + 1 + a.m < 2^w := by
    simp only [a,COO.size,COO.width,COO.height,COO.weights,COO.columns]
    omega
  exact COO.mulVec_exact a (s := MatrixAlgorithms.initial (COO.enc.encode a)) rfl
    (initial_slice _) wide fit

theorem Approximates.evaluates (h : G.Approximates ps K) (wide : 8 ≤ w)
    (room : 4*memberships univ ps + Fintype.card V + 6 < 2^w) :
    G.Evaluates ps K w := by
  rw [← row_count] at room
  unfold Row at room
  constructor
  · intro d
    refine ⟨_,?_,fun _ hr => h.operator d hr⟩
    rw [← row_count]
    have z := multiply (G.operator ps) (COO.flatten d) wide (by omega)
    rw [show 20*Fintype.card (Row ps) = 4*Fintype.card (Row ps) + 16*Fintype.card (Row ps)
        by omega]
    exact z
  intro y
  rw [← row_count]
  have run := multiply (G.operator ps).swap (COO.flatten y) wide (by omega)
  rw [COO.matrix_swap,Network.operator,COO.groups_transpose] at run
  exact run

theorem Input.evaluates [FairRoutine V E] (g : G.Input b) (wide : 8 ≤ w)
    (room : 4*((b+1)*Fintype.card V) + Fintype.card V + 6 < 2^w) :
    let k := confidence b b
    SC.risk (fun t : Tape V b k =>
      G.Evaluates (levels id (G.generate b k t).1) (qualityBound b k) w) ≤ 1/2^b := by
  apply le_trans _ g.approximator
  apply SC.risk_mono
  intro t ok
  exact ok.2.2.1.evaluates wide (by rwa [ok.2.1])

end GraphAlgorithms.Congestion.Network
