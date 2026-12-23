import Algorithms.Graph.Connectivity.Search
import Algorithms.Graph.Connectivity.Theory.Indexed
import Algorithms.Structures.Traversal.Component

/-! Read a network, return its bottleneck in register 20 and write
the indicator of the strict component containing physical vertex zero.
Register 21 advances to the first free slot after the indicator. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms MatrixAlgorithms.Kernel Kruskal RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) {s : D} {q w : ℕ}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E

def firstVertex (hn : 2 ≤ N) : V := (Fintype.equivFin V).symm ⟨0,by omega⟩

def bottleneckCode : Block :=
  .seq search <| .seq (.op (.const 16 (.word 0))) <| .seq UnionFind.component
    (.op (.alu .wordAdd 21 ![21,17]))

def bottleneckTime (n m : ℕ) := Kruskal.time n m + (1 + (UnionFind.componentTime n + 1))

def componentMask (r : V) (t : ℝ) (i : Fin N) : ℝ :=
  if (Fintype.equivFin V).symm i ∈ G.componentAbove r t then 1 else 0

theorem bottleneckCode_spec (es : List E) (all : ∀ e, e ∈ es) (hn : 2 ≤ N)
    (pos : ∀ e, 0 < G.cap e)
    (conn : ∀ P : V → Prop, (∀ e, P (G.src e) ↔ P (G.dst e)) → ∀ v, P v → ∀ u, P u)
    (zero : s.regs 0 = .inl 0) (dest : s.regs 21 = .inl q)
    (stored : OutputsSlice s.mem 0 (Edges.graphEnc.encode ⟨N,M,G.indexed⟩))
    (safe : COO.width M + space N M ≤ q) (room : q+N < 2^w) :
    let r := firstVertex hn
    let t := (G.bottleneck es r).1
    ∃ d, ExecWithin w bottleneckCode s d (bottleneckTime N M) ∧
      d.regs 0 = .inl 0 ∧ d.regs 20 = .inr t ∧ d.regs 21 = .inl (q+N) ∧
      Holds d q (G.componentMask r t) ∧
      OutputsSlice d.mem 0 (Edges.graphEnc.encode ⟨N,M,G.indexed⟩) ∧
      ∀ i, q+N ≤ i → d.mem i = s.mem i := by
  intro r t
  have wide : 2*N < 2^w := by unfold space at safe; omega
  obtain ⟨a,xs,run,sort,keys,tab,z,one,level,rest⟩ :=
    search_spec (G := G.indexed) zero stored wide (by omega)
  have eq : (sweep G.indexed 0 xs).level = t :=
    G.indexed_threshold (G.bottleneck_spec es r all hn pos conn) pos sort keys
  rw [eq] at tab level
  let b := a.set 16 (.inl 0)
  have ptr := (Frame.saved run 21 (by decide)).trans dest
  have root : b.regs 16 = .inl (Fintype.equivFin V r).val := by
    simp [b,Data.set,r,firstVertex]
  obtain ⟨c,mark,mask,fr⟩ := UnionFind.component_spec (Fintype.equivFin V r)
    (s := b) (tab.keep rfl rfl rfl) root one ptr (by unfold forest; unfold space at safe; omega) room.le
  have inc := exec_wordAdd (dst := 21) ((Frame.saved mark 21 (by decide)).trans ptr)
    ((Frame.saved mark 17 (by decide)).trans tab.len) room
  refine ⟨_,run.seq ((exec_word (Nat.two_pow_pos w)).within.seq (mark.seq inc.within)),
    (Frame.saved mark 0 (by decide)).trans z,(Frame.saved mark 20 (by decide)).trans level,
    rfl,?_,?_,fun i hi => (fr i (.inr hi)).trans (rest i (.inr (by omega)))⟩
  · intro i
    exact (mask i).trans (by simp [UnionFind.indicator,G.indexed_component t r keys,componentMask])
  apply Record.keepSlice stored
  intro i _ hi
  change i < 0+(G.indexed.cells ++ [Sum.inl (β := ℝ) N]).length at hi
  rw [zero_add,List.length_append,Graph.cells,COO.triples_length] at hi
  have lt : i < COO.width M := hi
  exact (fr i (.inl (by omega))).trans (rest i (.inl lt))

end GraphAlgorithms.Congestion.Network
