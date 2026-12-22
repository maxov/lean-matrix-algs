import Algorithms.Graph.Congestion.Theory.History
import Algorithms.Matrix.Sparse.MulVec

/-! Application cost of an implicit projection, as a list of calls to
the verified COO kernel. The matrices are supplied already encoded.
The count includes each halt and excludes preparation of call inputs. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m z w : ℕ}

def Layer.input (l : Layer m z) (x : Vec m) : COO.Input := ⟨⟨m,m,l.z,l.op⟩,x⟩

def Layer.Executes (l : Layer m z) (w : ℕ) (x y : Vec m) (cost : ℕ) :=
  ExecutesSlice (M := real) w (COO.program.program 16)
    (.initList (.inl 0) (COO.enc.encode (l.input x)))
    (vectorEnc.encode (List.ofFn y)) cost

theorem Layer.run (l : Layer m z) (x : Vec m) (wide : 8 ≤ w)
    (room : 3*z+2*m+6 < 2^w) :
    l.Executes w x (Layer.eval x l) (4*m+16*l.z+25) := by
  have bound := l.bound
  have fit : COO.size (l.input x) + 1 + (l.input x).m < 2^w := by
    simp only [COO.size,COO.width,COO.height,COO.weights,COO.columns,input]
    omega
  exact COO.mulVec_exact (l.input x) (s := MatrixAlgorithms.initial (COO.enc.encode (l.input x))) rfl
    (initial_slice _) wide fit

inductive Calls (w : ℕ) : List (Layer m z) → Vec m → Vec m → ℕ → Prop
  | nil (x) : Calls w [] x x 0
  | cons {l ls x y u a b} (call : Layer.Executes (m := m) (z := z) l w x y a)
      (tail : Calls w ls y u b) : Calls w (l :: ls) x u (a+b)

theorem calls_bound (ls : List (Layer m z)) (x : Vec m) (wide : 8 ≤ w)
    (room : 3*z+2*m+6 < 2^w) :
    ∃ cost, Calls w ls x (ls.foldl Layer.eval x) cost ∧ cost ≤ ls.length*(4*m+16*z+25) := by
  induction ls generalizing x with
  | nil => exact ⟨_,.nil _,by simp⟩
  | cons l ls ih =>
    obtain ⟨b,tail,le⟩ := ih (Layer.eval x l)
    refine ⟨_,.cons (l.run x wide room) tail,?_⟩
    rw [List.length_cons,Nat.succ_mul ls.length]
    have := l.bound
    omega

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Network V E} {A : Finset V} {s : Position V} {i : ℕ}

theorem Represented.run (h : G.Represented A i s) (wide : 8 ≤ w)
    (room : 3*G.entryLimit A + 2*A.card + 6 < 2^w) :
    ∃ ls : List (Layer A.card (G.entryLimit A)), ls.length ≤ i ∧
      ∀ ε, ∃ cost, Calls w ls (COO.pack A (fun v => SC.sg (ε v)))
          (COO.pack A (projection s.rows ε)) cost ∧
        cost ≤ i * (4*A.card + 16*G.entryLimit A + 25) := by
  obtain ⟨ls,len,eq⟩ := h
  refine ⟨ls,len,fun ε => ?_⟩
  rw [eq]
  obtain ⟨b,run,le⟩ := calls_bound ls (COO.pack A (fun v => SC.sg (ε v))) wide room
  exact ⟨b,run,le.trans (Nat.mul_le_mul_right _ len)⟩

end GraphAlgorithms.Congestion.Network
