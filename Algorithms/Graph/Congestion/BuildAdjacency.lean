import Algorithms.Graph.Congestion.ScanEdges
import Algorithms.Matrix.Indexed.FillWord

/-! Start from an encoded graph and unrestricted scratch memory. Clear
only the vertex heads, then prepend the two records for each edge. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Incidences
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence MatrixAlgorithms
variable {V E : Type} [DecidableEq V] [Fintype V] {G : Network V E}
    {a m w p : ℕ} {order : Fin m ≃ E} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open scoped Classical
variable {n : ℕ}

structure Input (s : D) (n a p : ℕ) : Prop extends Kernel.Bounds s n where
  zero : s.regs 0 = .inl 0
  dir : s.regs 4 = .inl a
  graph : s.regs 7 = .inl p

def locate : Block :=
  .seq (.op (.alu .wordAdd 13 ![4,2])) <| .seq (.op (.copy 12 4)) <|
  .seq (.op (.copy 16 2)) <| .seq (.op (.load 2 7)) <|
  .seq (.op (.alu .wordAdd 7 ![7,1])) <| .seq (.op (.alu .wordAdd 5 ![7,2])) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.alu .wordAdd 6 ![5,2])) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) (.op (.copy 3 0))

theorem locate_spec (input : Input s n a p) (len : s.mem p = .inl m)
    (sep : p+3*m+3 ≤ a) (fit : a+n < 2^w) :
    ∃ t, Exec w locate s t 10 ∧ Header t m a p ∧ t.regs 3 = .inl 0 ∧
      t.regs 13 = .inl (a+n) ∧ t.regs 16 = .inl n ∧ t.regs 0 = .inl 0 ∧
      t.regs 15 = s.regs 15 ∧ t.mem = s.mem := by
  refine ⟨_,thenDo 9 (exec_wordAdd input.dir input.len fit) <|
    thenDo 8 (exec_copy (n := a) (by exact input.dir) (by omega)) <|
    thenDo 7 (exec_copy (n := n) (by exact input.len) (by omega)) <|
    thenDo 6 (exec_read (a := p) (v := .inl m) (by exact input.graph) (by exact len)
      (by omega) (decide_eq_true (by omega : m < 2^w))) <|
    thenDo 5 (exec_wordAdd (u := p) (v := 1) (by exact input.graph) (by exact input.one) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := p+1) (v := m) rfl rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := p+1+m) (v := 1) rfl (by exact input.one) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := p+1+m+1) (v := m) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := p+1+m+1+m) (v := 1) rfl (by exact input.one) (by omega)) <|
    exec_copy (n := 0) (by exact input.zero) (by omega),
    ⟨input.one,rfl,rfl,?_,?_,rfl⟩,rfl,rfl,rfl,input.zero,rfl,rfl⟩
  · rw [show p+COO.columns m = p+1+m+1 by unfold COO.columns; omega]; rfl
  rw [show p+COO.weights m = p+1+m+1+m+1 by unfold COO.weights COO.columns; omega]; rfl

def build : Block := .seq (Kernel.fillWord 0) (.seq locate scanEdges)

structure Done (s : D) (n a m : ℕ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  dir : s.regs 12 = .inl a
  next : s.regs 13 = .inl (limit a n m)
  size : s.regs 16 = .inl n

theorem build_spec (input : Input s N a p) (data : OutputsSlice s.mem p (G.indexedBy order).cells)
    (sep : p+3*m+3 ≤ a) (fit : limit a N m < 2^w) :
    ∃ t, Exec w build s t (N*6+m*27+15) ∧ Done t N a m ∧ Stored G order a t ∧
      t.regs 15 = s.regs 15 ∧ Kernel.Outside s t a (N+6*m) := by
  have space : a+N < 2^w := by unfold limit at fit; omega
  obtain ⟨u,clear,_,empty,reg,fr⟩ := Kernel.fillWord_spec input.toBounds input.dir input.zero
    (by decide) (by omega) space.le (by omega)
  have head : Input u N a p :=
    ⟨⟨(reg _ (by decide)).trans input.one,(reg _ (by decide)).trans input.len⟩,
      (reg _ (by decide)).trans input.zero,(reg _ (by decide)).trans input.dir,
      (reg _ (by decide)).trans input.graph⟩
  have arr : OutputsSlice u.mem p (G.indexedBy order).cells := by
    apply Algebraic.Record.keepSlice data
    intro j _ upper
    rw [Graph.cells_length] at upper
    exact fr j (by omega)
  have len := (COO.unpack_arrays (s := u) (A := (G.indexedBy order).coords) arr).1
  obtain ⟨v,addr,ready,idx,ptr,size,zero,depth,mem⟩ := locate_spec head len sep space
  obtain ⟨t,scan,next,out,k⟩ := scanEdges_spec (G := G) (order := order) fit sep ready
    (by rw [mem]; exact arr) idx ptr (fun i => (congrFun mem _).trans (empty (enumV i)))
  rw [show N*6+m*27+15 = N*6+3+(10+(m*27+2)) by omega]
  refine ⟨t,clear.seq (addr.seq scan),
    ⟨(k.reg _ (by unfold scratch; decide)).trans zero,
      (k.reg _ (by unfold scratch; decide)).trans ready.one,
      (k.reg _ (by unfold scratch; decide)).trans ready.dir,next,
      (k.reg _ (by unfold scratch; decide)).trans size⟩,out,
    (k.reg _ (by unfold scratch; decide)).trans (depth.trans (reg _ (by decide))),?_⟩
  intro j hj
  exact (k.mem _ (by simp [Set.mem_Ico,limit]; omega)).trans
    ((congrFun mem _).trans (fr _ (by omega)))

end GraphAlgorithms.Congestion.Network.Incidences
