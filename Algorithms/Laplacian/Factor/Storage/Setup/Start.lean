import Algorithms.Laplacian.Factor.Storage.Setup.Init
import Algorithms.Laplacian.Solve.Refinement.Input

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w n m M r N p : ℕ} {s t : D} {x : Arena (n+1) M} {H : Bag (n+1)}
  {G : Graph n m} {d : Vec n} {supply : Supply (n+1) M}

def reserve : Block :=
  .seq (.op (.alu .wordMul 11 ![23,19])) <|
  .seq (.op (.alu .wordAdd 4 ![4,23])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <| .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,23])) <| .seq (.op (.alu .wordAdd 20 ![4,23])) <|
  .seq (.op (.alu .wordAdd 21 ![20,23])) <| .seq (.op (.alu .wordMul 8 ![23,11]))
    (.op (.alu .wordAdd 22 ![21,8]))

theorem reserve_spec {x : Arena N M} (base : s.regs 4 = .inl x.tickets)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (dim : s.regs 23 = .inl N) (size : s.regs 19 = .inl M) (fit : x.high < 2^w) :
    ∃ t, Exec w reserve s t 9 ∧ Header x t ∧ t.regs 4 = .inl x.flags := by
  have eq := x.layout
  have hi : x.ends = x.rows+N+N*(N*M)+N*(N*M) := rfl
  have val : x.rows+N+N*(N*M) < 2^w := by omega
  refine ⟨_,thenDo 8 (exec_wordMul dim size (by omega) (by omega) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := x.tickets) (v := N) (by exact base) (by exact dim) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := x.u) (v := N*M) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordAdd (u := x.v) (v := N*M) rfl rfl (by omega)) <|
    thenDo 4 (exec_wordAdd (u := x.pool) (v := N) rfl (by exact dim) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := x.flags) (v := N) rfl (by exact dim) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := x.rows) (v := N) rfl (by exact dim) (by omega)) <|
    thenDo 1 (exec_wordMul (i := N) (j := N*M) (by exact dim) rfl (by omega) (by omega) (by omega))
      (exec_wordAdd (u := x.rows+N) (v := N*(N*M)) rfl rfl val),
    ⟨⟨one,rfl,rfl,rfl,dim⟩,zero,size⟩,rfl⟩

open Refinement (Problem cache number)

def arena (a : Problem) (r : ℕ) : Arena (a.n+1) ((a.m+a.n)*r) := ⟨cache a+1+1⟩

def setup : Block :=
  .seq (loadAt 16 4 4 1) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) <| .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.copy 15 12)) <|
  .seq (.op (.alu .wordAdd 23 ![14,1])) <|
  .seq (.op (.alu .wordAdd 13 ![2,14])) <|
  .seq (.op (.copy 14 2)) <| .seq (.op (.copy 2 13)) <|
  .seq (.op (.alu .wordMul 19 ![2,16])) <|
  .seq (.op (.alu .toField 17 ![16])) (.op (.const 18 (.rational 0)))

def start : Block := .seq (LapMatrix.locate false) (.seq setup reserve)

variable {a : Problem}

theorem start_spec (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (wide : r < 2^w) (fit : (arena a r).high < 2^w) :
    let x := arena a r
    ∃ t, Exec w start s t 35 ∧ Header x t ∧
      GroundData a.G a.x r ((a.n+1)*((a.m+a.n)*r)) x.rows t ∧
      t.regs 4 = .inl x.flags ∧ t.mem = s.mem := by
  let x := arena a r
  have eq := x.layout
  change x.high < 2^w at fit
  have off : x.tickets = number a + 1 + 1 + 1 := rfl
  have room : number a < 2^w := by omega
  obtain ⟨d,run,h,n,_,mem⟩ := LapMatrix.locate_spec false (a := a.toRequest)
    zero (Refinement.unpack a data).1 room
  have pos : COO.width a.m+a.n ≤ number a := h.vector
  have size : a.m+a.n < 2^w := by
    unfold COO.width COO.height COO.weights COO.columns at pos
    omega
  have vec : COO.width a.m < 2^w := by omega
  have num : d.regs 4 = .inl (number a) := h.ptr.dest
  have scale : ∃ u, Exec w setup d u 12 ∧ u.regs 4 = .inl x.tickets ∧
      u.regs 2 = .inl (a.m+a.n) ∧ u.regs 14 = .inl a.m ∧ u.regs 15 = .inl (COO.width a.m) ∧
      u.regs 16 = .inl r ∧ u.regs 17 = .inr (r:ℝ) ∧ u.regs 18 = .inr 0 ∧
      u.regs 19 = .inl ((a.m+a.n)*r) ∧ u.regs 23 = .inl (a.n+1) := by
    refine ⟨_,thenDo 10 (exec_loadWordAt num h.ptr.one (by omega) wide
      ((congrFun mem _).trans count)) <|
      thenDo 9 (exec_wordAdd (u := number a+1) (v := 1) rfl (by exact h.ptr.one) (by omega)) <|
      thenDo 8 (exec_wordAdd (u := number a+1+1) (v := 1) rfl (by exact h.ptr.one) (by omega)) <|
      thenDo 7 (exec_copy (n := COO.width a.m) (by exact h.ptr.vec) vec) <|
      thenDo 6 (exec_wordAdd (u := a.n) (v := 1) (by exact n) (by exact h.ptr.one) (by omega)) <|
      thenDo 5 (exec_wordAdd (u := a.m) (v := a.n) (by exact h.ptr.len) (by exact n) size) <|
      thenDo 4 (exec_copy (n := a.m) (by exact h.ptr.len) (by omega)) <|
      thenDo 3 (exec_copy (n := a.m+a.n) rfl size) <|
      thenDo 2 (exec_wordMul (i := a.m+a.n) (j := r) rfl rfl size wide (by omega)) <|
      thenDo 1 (exec_toField (i := r) rfl wide) exec_zero,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,init,base,len,m,q,split,cast,z,sz,dim⟩ := scale
  have f := Frame.scratch init.within {j | j = 2 ∨ j = 4 ∨ 13 ≤ j.val} (by decide)
  have old := Frame.scratch run.within {j | j ≠ 0} (by decide)
  obtain ⟨t,work,head,ptr⟩ := reserve_spec base ((f.reg 0 (by decide)).trans
    ((old.reg 0 (by decide)).trans zero)) ((f.reg 1 (by decide)).trans h.ptr.one) dim sz fit
  have g := Frame.scratch work.within {j | j = 4 ∨ j = 8 ∨ j = 11 ∨ 20 ≤ j.val} (by decide)
  have md : t.mem = d.mem := g.mem_eq.trans f.mem_eq
  refine ⟨_,run.seq (init.seq work),head,⟨head.toPointers,
    (g.reg 2 (by decide)).trans len,
    (g.reg 7 (by decide)).trans ((f.reg 7 (by decide)).trans h.ptr.rows),
    (g.reg 5 (by decide)).trans ((f.reg 5 (by decide)).trans h.ptr.cols),
    (g.reg 6 (by decide)).trans ((f.reg 6 (by decide)).trans h.ptr.weights),
    (g.reg 14 (by decide)).trans m,(g.reg 15 (by decide)).trans q,
    (g.reg 16 (by decide)).trans split,(g.reg 17 (by decide)).trans cast,
    (g.reg 18 (by decide)).trans z,?_,fun i => (congrFun md _).trans (h.data i),
    by change COO.width a.m+a.n ≤ x.rows; omega⟩,ptr,md.trans mem⟩
  exact ⟨fun i => (congrFun md _).trans (h.edges.row i),
    fun i => (congrFun md _).trans (h.edges.col i),
    fun i => (congrFun md _).trans (h.edges.weight i)⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
