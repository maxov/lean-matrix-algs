import Algorithms.Graph.Congestion.RegionLoop
import Algorithms.Graph.Congestion.InstallLevel
import Algorithms.Matrix.Indexed.Identity

/-! Initialize a level from dimensions alone. The root vertex list is
the identity array for the input enumeration. No precomputed regions,
length headers or decisions are part of the initial memory. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [DecidableEq V] [Fintype V] {b k n w : ℕ} {s t : D}
    {l : Layout n} {e : V ≃ Fin n}

def root (a : Fin (Network.depth b) → Draw V b k) : Region V b k := ⟨Network.depth b,univ,a⟩

theorem root_keys : vertices (Fintype.equivFin V) univ =
    Levels.words (n := Fintype.card V) id := by
  rw [vertices,Stable.keys_eq,vertexOrder]
  simp [Levels.words,List.map_ofFn,Function.comp_def]

structure Header (l : Layout n) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  size : s.regs 2 = .inl n
  depth : s.regs 15 = .inl l.depth
  base : s.regs 16 = .inl l.base

structure Setup (l : Layout n) (s : D) : Prop extends Header l s where
  ptr : s.regs 17 = .inl l.base
  output : s.regs 19 = .inl l.out
  pending : s.regs 14 = .inl l.pending
  tmp : s.regs 18 = .inl l.tmp
  dst : s.regs 4 = .inl l.pending

def addresses : Block :=
  .seq (.op (.copy 17 16)) <| .seq (.op (.alu .wordAdd 3 ![15,1])) <|
  .seq (.op (.alu .wordAdd 3 ![3,3])) <| .seq (.op (.alu .wordAdd 19 ![16,3])) <|
  .seq (.op (.alu .wordAdd 3 ![2,2])) <| .seq (.op (.alu .wordAdd 14 ![19,3])) <|
  .seq (.op (.alu .wordAdd 18 ![14,3])) (.op (.copy 4 14))

theorem Header.addresses (h : Header l s) (room : l.Fits w) :
    ∃ t, Exec w Traversal.addresses s t 8 ∧ Setup l t ∧ t.mem = s.mem := by
  have fit := room.bounds
  unfold Layout.Fits at room
  have out : l.out = l.base + (l.depth+1+(l.depth+1)) := by rw [Layout.out,Nat.mul_two]
  have src : l.pending = l.out+(n+n) := by rw [Layout.pending,Nat.mul_two]
  have tmp : l.tmp = l.pending+(n+n) := by rw [Layout.tmp,Layout.mask,Nat.add_assoc]
  refine ⟨_,thenDo 7 (exec_copy h.base (by omega)) <|
    thenDo 6 (exec_wordAdd (u := l.depth) (v := 1) (by exact h.depth) (by exact h.one) (by omega)) <|
    thenDo 5 (exec_wordAdd (u := l.depth+1) (v := l.depth+1) rfl rfl (by omega)) <|
    thenDo 4 (exec_wordAdd (u := l.base) (v := l.depth+1+(l.depth+1)) (by exact h.base) rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := n) (v := n) (by exact h.size) (by exact h.size) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := l.out) (v := n+n) (by rw [out]; rfl) rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := l.pending) (v := n+n) (by rw [src]; rfl) rfl (by omega)) <|
    exec_copy (n := l.pending) (by rw [src]; rfl) (by omega),
    ⟨⟨h.zero,h.one,h.size,h.depth,h.base⟩,rfl,by rw [out]; rfl,by rw [src]; rfl,
      by rw [tmp]; rfl,rfl⟩,rfl⟩

def initializeLevel : Block :=
  .seq addresses (.seq Levels.identity (Algebraic.Record.emit 17 1 [15,2]))

theorem Header.start {l : Layout (Fintype.card V)} (h : Header l s) (room : l.Fits w)
    (tape : Fin (Network.depth b) → Draw V b k) (depthEq : l.depth = Network.depth b) :
    ∃ t, ExecWithin w initializeLevel s t (Fintype.card V*6+15) ∧
      Live l (Fintype.equivFin V) [root tape] [] t ∧ Preserved l l.limit s t := by
  have le := room.bounds
  obtain ⟨u,setup,ready,mem⟩ := h.addresses room
  have space : l.pending+Fintype.card V ≤ 2^w :=
    le.2.2.2.1.trans (le.2.2.2.2.1.trans (Nat.le_of_lt room))
  obtain ⟨v,init,keys,keep,fr⟩ := Levels.identity_spec ⟨ready.one,ready.size⟩ ready.dst
    le.2.2.2.2.2.1 space
  have empty : Pending l ([] : List (Region V b k)) v :=
    Stack.records_iff.mpr ⟨(keep 17 (by decide)).trans ready.ptr,by simp [Stack.imageOf,OutputsSlice]⟩
  have ok : Worklist.Fits Region.remaining l.depth [root tape] := ⟨depthEq.ge,trivial⟩
  have rcard : (root tape).vertices.card = Fintype.card V := card_univ
  obtain ⟨t,push,pending,saved⟩ := empty.put (Fintype.equivFin V) room ok
    ((keep 1 (by decide)).trans ready.one) (i := 15) (j := 2) (by decide) (by decide)
    (by rw [root]; exact (keep 15 (by decide)).trans (ready.depth.trans (by rw [depthEq])))
    (by rw [rcard]; exact (keep 2 (by decide)).trans ready.size)
  have stable (i : Reg) (j : i ≠ 17) (p : Kernel.Protected i) :=
    (saved.reg i j).trans (keep i p)
  refine ⟨t,(setup.within.seq (init.seq push.within)).mono (by omega),
    ⟨ok,pending,⟨⟨(stable 0 (by decide) (by decide)).trans ready.zero,
      (stable 1 (by decide) (by decide)).trans ready.one,
      (stable 16 (by decide) (by decide)).trans ready.base,
      (stable 18 (by decide) (by decide)).trans ready.tmp⟩,
      by rw [queue_length,rcard]; simp [GroupStream.size,queue],
      (stable 14 (by decide) (by decide)).trans ready.pending,
      (stable 19 (by decide) (by decide)).trans ready.output,?_,by simp [stream,OutputsSlice]⟩⟩,?_⟩
  · rw [queue_cons,show queue (Fintype.equivFin V) ([] : List (Region V b k)) = [] from rfl,
      List.append_nil,root,root_keys]
    exact Algebraic.Record.keepSlice keys (fun j lo _ => saved.mem j
      (fun m => (Nat.not_lt.mpr (le.2.1.trans lo)) m.2))
  intro j hj
  have mask : l.pending+Fintype.card V = l.mask := rfl
  exact (saved.mem j (by simp [Set.mem_Ico]; omega)).trans
    ((fr j (by omega)).trans (congrFun mem j))

end GraphAlgorithms.Congestion.Network.Traversal
