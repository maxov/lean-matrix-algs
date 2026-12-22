import Algorithms.Laplacian.Factor.Storage.Output.Packed
import Algorithms.Laplacian.Elimination.Theory.Incidence.Supply
import Algorithms.Laplacian.Elimination.PivotDraw
import Algorithms.Laplacian.Sampling.Clique.BatchRun

/-! Memory for the sampled builder. The only input in this region is a flat
sequence of pivot and edge tickets. Only initialized prefixes of the history,
the two live buffers and the sparse factor are read. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section


structure Arena (N M : ℕ) where
  tickets : ℕ

variable {N M w n q : ℕ} {s t : D} {x : Arena N M} {a : Store N} {k : Fin N}
  {V dead : Finset (Fin N)} {H : Bag N} {supply : Supply N M}

namespace Arena

abbrev u (x : Arena N M) := x.tickets+N
abbrev v (x : Arena N M) := x.u+N*M
abbrev pool (x : Arena N M) := x.v+N*M
abbrev flags (x : Arena N M) := x.pool+N
abbrev rows (x : Arena N M) := x.flags+N
abbrev ends (x : Arena N M) := stop x.rows N (N*M)
abbrev wt (x : Arena N M) := x.ends+M
abbrev factor (x : Arena N M) := x.wt+M
abbrev scratch (x : Arena N M) := piv x.factor (N*M)+N
abbrev high (x : Arena N M) := x.scratch+4*M+3

theorem layout (x : Arena N M) :
    x.u = x.tickets+N ∧ x.v = x.u+N*M ∧ x.pool = x.v+N*M ∧
    x.flags = x.pool+N ∧ x.rows = x.flags+N ∧ x.rows+N ≤ x.ends ∧
    x.ends = stop x.rows N (N*M) ∧ x.wt = x.ends+M ∧ x.factor = x.wt+M ∧
    piv x.factor (N*M) = x.factor+1+N*M+N*M+N*M ∧
    x.scratch = piv x.factor (N*M)+N ∧ x.high = x.scratch+4*M+3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,by unfold ends stop values ids; omega,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Arena

structure Loaded (x : Arena N M) (supply : Supply N M) (s : D) : Prop where
  pick : ∀ i : Fin N, s.mem (x.tickets+i.val) = .inr (supply.pick i).val
  u : ∀ (i : Fin N) (j : Fin M), s.mem (x.u+i.val*M+j.val) = .inr (supply.u i j).val
  v : ∀ (i : Fin N) (j : Fin M), s.mem (x.v+i.val*M+j.val) = .inr (supply.v i j).val

theorem ticket_bound (k : Fin N) (M : ℕ) : k.val*M+M ≤ N*M := by
  simpa [Nat.succ_mul] using Nat.mul_le_mul_right M k.isLt

theorem Loaded.keep (h : Loaded x supply s) (mem : ∀ i, i < x.pool → t.mem i = s.mem i) :
    Loaded x supply t := by
  have layout := x.layout
  exact ⟨fun i => (mem _ (by omega)).trans (h.pick i),
    fun i j => (mem _ (by have := ticket_bound i M; omega)).trans (h.u i j),
    fun i j => (mem _ (by have := ticket_bound i M; omega)).trans (h.v i j)⟩

structure Header (x : Arena N M) (s : D) : Prop extends Pointers N (N*M) x.rows s where
  zero : s.regs 0 = .inl 0
  size : s.regs 19 = .inl M

abbrev HighReg (i : Reg) := i.val < 2 ∨ 19 ≤ i.val

theorem Header.keep (h : Header x s) (same : ∀ i, HighReg i → t.regs i = s.regs i) :
    Header x t := by
  obtain ⟨⟨one,len,lab,wt,dim⟩,zero,size⟩ := h
  constructor
  · constructor <;> rwa [same _ (by decide)]
  all_goals rwa [same _ (by decide)]

structure StateWith (x : Arena (n+1) M) (source : D → Prop) (V : Finset (Fin (n+1)))
    (v : Fin q → Fin (n+1)) (a : Store (n+1)) (dead : Finset (Fin (n+1)))
    (H : Bag (n+1)) (s : D) : Prop where
  header : Header x s
  pool : Pool.Machine.Stored V v x.pool s
  rows : Rows ((n+1)*M) x.rows H s
  marked : Marked dead x.flags s
  packed : Packed V a x.factor ((n+1)*M) s
  tape : source s
  edges : live dead H = a.edges
  fresh : ∀ k ∈ V, k ∉ dead
  ground : 0 ∉ V
  history : H.length+q*M ≤ (n+1)*M
  draws : a.draws+q*M ≤ (n+1)*M

abbrev State (x : Arena (n+1) M) (supply : Supply (n+1) M) :=
  StateWith (q := q) x (Loaded x supply)

end
end GraphAlgorithms.Elim.Incidence.Machine
