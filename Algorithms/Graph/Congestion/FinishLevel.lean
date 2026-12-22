import Algorithms.Graph.Congestion.StartLevel

/-! Recover the dimensions from the exhausted input cursor and stack
bounds. The next row starts where this level's stack used to begin. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {b k n w q : ℕ} {s t : D} {l : Layout n} {e : V ≃ Fin n} {ys : List (V × List V)}

def Layout.next (l : Layout n) : Layout n := ⟨l.base+n,l.depth⟩

def position : Block :=
  .seq (.op (.alu .wordSub 2 ![18,14])) <| .seq (.op (.alu .wordSub 4 ![16,2])) <|
  .seq (.op (.alu .wordSub 3 ![14,2])) <| .seq (.op (.alu .wordSub 3 ![3,2])) <|
  .seq (.op (.alu .wordSub 3 ![3,2])) <| .seq (.op (.alu .wordSub 15 ![3,16])) <|
  .seq (.op (.alu .wordAdd 5 ![1,1])) <| .seq (.op (.alu .wordDiv 15 ![15,5])) <|
  .seq (.op (.alu .wordSub 15 ![15,1])) <| .seq (.op (.copy 7 19))
    (.op (.alu .wordAdd 16 ![16,2]))

theorem Buffers.position (h : Buffers (b := b) (k := k) l e [] ys s) (room : l.Fits w)
    (before : n ≤ l.base) :
    ∃ t, Exec w Traversal.position s t 11 ∧ Header l.next t ∧ t.mem = s.mem ∧
      t.regs 4 = .inl (l.base-n) ∧ t.regs 3 = .inl l.out ∧ t.regs 7 = .inl (l.out+(stream e ys).length) := by
  have cap := h.prefix
  have le := room.bounds
  unfold Layout.Fits at room
  have a : l.out = l.base + (l.depth+1)*2 := rfl
  have p : l.pending = l.out+n*2 := rfl
  have m : l.mask = l.pending+n := rfl
  have u : l.tmp = l.mask+n := rfl
  have size : GroupStream.size ys = n := h.mass
  have src : s.regs 14 = .inl l.mask := by rw [h.src,size]; rfl
  have diff : l.tmp-l.mask = n := by omega
  have start : l.pending-n-n = l.out := by omega
  have depthEq : (l.out-l.base)/2 = l.depth+1 := by omega
  refine ⟨_,thenDo 10 (exec_wordSub h.tmp src (by omega) (by omega)) <|
    thenDo 9 (exec_wordSub (i := l.base) (j := n) (by exact h.base) (by exact congrArg Sum.inl diff) (by omega) before) <|
    thenDo 8 (exec_wordSub (i := l.mask) (j := n) (by exact src) (by exact congrArg Sum.inl diff) (by omega) (by omega)) <|
    thenDo 7 (exec_wordSub (i := l.pending) (j := n) (by exact congrArg Sum.inl (show l.mask-n = l.pending by omega))
      (by exact congrArg Sum.inl diff) (by omega) (by omega)) <|
    thenDo 6 (exec_wordSub (i := l.pending-n) (j := n) rfl (by exact congrArg Sum.inl diff) (by omega) (by omega)) <|
    thenDo 5 (exec_wordSub (i := l.out) (j := l.base) (by exact congrArg Sum.inl start) (by exact h.base)
      (by omega) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := 1) (v := 1) (by exact h.one) (by exact h.one) (by omega)) <|
    thenDo 3 (exec_wordDiv (i := l.out-l.base) (j := 2) rfl rfl (by omega) (by omega) (by decide)) <|
    thenDo 2 (exec_wordSub (i := l.depth+1) (j := 1) (by exact congrArg Sum.inl depthEq)
      (by exact h.one) (by omega) (by omega)) <|
    thenDo 1 (exec_copy (n := l.out+(stream e ys).length) (by exact h.dst) (by omega)) <|
    exec_wordAdd (u := l.base) (v := n) (by exact h.base) (by exact congrArg Sum.inl diff) (by omega),
    ⟨h.zero,h.one,by exact congrArg Sum.inl diff,?_,rfl⟩,rfl,rfl,?_,rfl⟩
  · rfl
  exact congrArg Sum.inl start


def finishLevel : Block := .seq position installLevel

theorem finishLevel_spec (G : Network V E) (r : Record V) (tape : Fin (depth b) → Draw V b k)
    (room : l.Fits w) (base : l.base = q+r.1.length*n+n)
    (h : Live (b := b) (k := k) l e [] (G.regionResult r.1 b k (root tape)) s)
    (prev : OutputsSlice s.mem q (r.1.flatMap (Refinement.row e))) :
    ∃ t, ExecWithin w finishLevel s t (n*25+18) ∧ Header l.next t ∧
      OutputsSlice t.mem q ((G.advance b k r tape).1.flatMap (Refinement.row e)) ∧
      ∀ j, j < q+r.1.length*n ∨ l.limit ≤ j → t.mem j = s.mem j := by
  obtain ⟨u,go,next,mem,dest,start,stop⟩ := h.data.position room (by omega)
  have le := room.bounds
  have cap : l.out+(G.regions e b k r tape).length ≤ l.pending := h.data.prefix
  have src : OutputsSlice u.mem l.out (G.regions e b k r tape) := by rw [mem]; exact h.data.output
  have hi : l.out+n*4 ≤ l.limit := by
    unfold Layout.limit Layout.tmp Layout.mask Layout.pending
    omega
  have offset : l.base-n = q+r.1.length*n := by omega
  rw [offset] at dest
  obtain ⟨t,run,out,_,fr⟩ := G.installLevel_spec e b k r tape next.one dest start stop
    (by omega) (hi.trans_lt room) (by rw [mem]; exact prev) src
  refine ⟨t,(go.within.seq run).mono (by omega),⟨(Frame.saved run 0 (by decide)).trans next.zero,
    (Frame.saved run 1 (by decide)).trans next.one,(Frame.saved run 2 (by decide)).trans next.size,
    (Frame.saved run 15 (by decide)).trans next.depth,(Frame.saved run 16 (by decide)).trans next.base⟩,
    out,?_⟩
  intro j hj
  have : l.pending = l.out+n*2 := rfl
  exact (fr j (by omega)).trans (congrFun mem j)

end GraphAlgorithms.Congestion.Network.Traversal
