import Algorithms.Graph.Electrical.Work
import Algorithms.Matrix.RowMajor.Output

/-! A graph of rates, a nonempty batch of right-hand sides (one per
row), and edge capacities. The solver shares one inverse across all rows. -/
namespace GraphAlgorithms.Electrical.Probe
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m q w p : ℕ} {s t : D} {G : Graph n m} {A Y : Mat q n} {c : Vec m}

structure Input where
  n : ℕ
  m : ℕ
  q : ℕ
  pos : 0 < q
  G : Graph n m
  A : Mat q n
  c : Vec m

def enc : ValueEncoding real Input :=
  (encProd COO.triplesEnc (encProd tableEnc vectorEnc)).comap
    (fun a => (a.G.coords.triples,⟨a.q,a.n,a.A⟩,List.ofFn a.c)) (by
      rintro ⟨n,m,q,h,G,A,c⟩ ⟨l,k,r,g,H,B,d⟩ eq
      obtain ⟨edges,table,cap⟩ := (Prod.mk.inj eq).imp_right Prod.mk.inj
      have hm : m = k := by simpa using congrArg List.length cap
      have hn : n = l := congrArg Dense.Table.n table
      have hq : q = r := congrArg Dense.Table.m table
      subst k l r
      simp at table
      rw [show G = H from Graph.cells_inj (congrArg COO.triplesEnc.encode edges),
        table,show c = d from List.ofFn_injective cap])

abbrev data (m : ℕ) := COO.height m+3
abbrev caps (n m q : ℕ) := data m+q*n+1
abbrev start (n m q : ℕ) := caps n m q+m
abbrev inv (n m q : ℕ) := start n m q+n*n
abbrev solved (n m q : ℕ) := inv n m q+n*n
abbrev result (n m q : ℕ) := solved n m q+q*n

structure Space (n m q w : ℕ) : Prop where
  rows : q < 2^w
  solve : inv n m q + Elimination.scratch n < 2^w
  loop : q*n*n < 2^w
  output : result n m q+3+m*q < 2^w

structure Stored (G : Graph n m) (A : Mat q n) (c : Vec m) (s : D) : Prop where
  size : s.mem 0 = .inl m
  edges : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords
  probes : Dense.Stored s (COO.height m) ⟨q,n,A⟩
  capacity : Holds s (caps n m q) c

theorem unpack {h : 0 < q} (input : OutputsSlice s.mem 0 (enc.encode ⟨n,m,q,h,G,A,c⟩)) :
    Stored G A c s := by
  obtain ⟨g,other⟩ := MatrixAlgorithms.split (l := G.cells)
    (r := tableEnc.encode ⟨q,n,A⟩ ++ vectorEnc.encode (List.ofFn c)) input
  obtain ⟨size,edges⟩ := COO.unpack_arrays (A := G.coords) g
  simp only [zero_add] at edges
  rw [Graph.cells,COO.triples_length,zero_add] at other
  obtain ⟨a,b⟩ := MatrixAlgorithms.split other
  rw [table_length,← Nat.add_assoc] at b
  exact ⟨size,edges,table_slice.mp a,(vector_slice.mp b).2⟩

theorem Stored.keep (h : Stored G A c s)
    (rest : ∀ j, j < start n m q → t.mem j = s.mem j) : Stored G A c t := by
  have len : start n m q = COO.height m+3+q*n+1+m := rfl
  have r : 1+m ≤ COO.height m := by unfold COO.height COO.weights COO.columns; omega
  have b : COO.columns m+m ≤ COO.height m := by unfold COO.height COO.weights; omega
  have v : COO.weights m+m ≤ COO.height m := le_refl _
  exact ⟨(rest _ (by omega)).trans h.size,
    ⟨fun i => (rest _ (by omega)).trans (h.edges.row i),
      fun i => (rest _ (by omega)).trans (h.edges.col i),
      fun i => (rest _ (by omega)).trans (h.edges.weight i)⟩,
    ⟨(rest _ (by omega)).trans h.probes.rows,(rest _ (by omega)).trans h.probes.cols,
      (rest _ (by omega)).trans h.probes.len,fun i => (rest _ (by have : i.val < q*n := i.isLt; omega)).trans (h.probes.data i)⟩,
    fun i => (rest _ (by unfold start; omega)).trans (h.capacity i)⟩

structure Layout (n m q : ℕ) (s : D) : Prop extends COO.Pointers s m 1
    (COO.columns m) (COO.weights m) (data m) (start n m q) where
  dim : s.regs 14 = .inl n
  count : s.regs 22 = .inl q
  cap : s.regs 21 = .inl (caps n m q)
  area : s.regs 20 = .inl (q*n)

def locate : Block :=
  .seq COO.locate <| .seq (.op (.load 22 14)) <| .seq (.op (.load 14 12)) <|
  .seq (.op (.alu .wordAdd 12 ![12,1])) <| .seq (.op (.load 20 12)) <|
  .seq (.op (.alu .wordAdd 12 ![12,1])) <| .seq (.op (.alu .wordAdd 21 ![12,20])) <|
  .seq (.op (.alu .wordAdd 21 ![21,1])) (.op (.alu .wordAdd 4 ![21,2]))

theorem locate_spec (zero : s.regs 0 = .inl 0) (h : Stored G A c s) (space : Space n m q w) :
    ∃ t, Exec w locate s t 18 ∧ Layout n m q t ∧ t.mem = s.mem := by
  have room := space.solve
  unfold inv start caps data Elimination.scratch at room
  obtain ⟨d,init,r,mem⟩ := COO.locate_spec zero h.size
    (by unfold COO.width; omega : COO.width m < 2^w)
  refine ⟨_,init.seq <| thenDo 7 (exec_read r.h ((congrFun mem _).trans h.probes.rows)
    (by omega) (decide_eq_true space.rows)) <|
    thenDo 6 (exec_read (a := COO.height m+1) (by exact r.w) ((congrFun mem _).trans h.probes.cols)
      (by omega) (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 5 (exec_wordAdd (u := COO.height m+1) (v := 1) (by exact r.w) (by exact r.one) (by omega)) <|
    thenDo 4 (exec_read (a := COO.height m+2) rfl ((congrFun mem _).trans h.probes.len)
      (by omega) (decide_eq_true (by omega : q*n < 2^w))) <|
    thenDo 3 (exec_wordAdd (u := COO.height m+2) (v := 1) rfl (by exact r.one) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := data m) (v := q*n) rfl rfl (by unfold data; omega)) <|
    thenDo 1 (exec_wordAdd (u := data m+q*n) (v := 1) rfl (by exact r.one) (by unfold data; omega))
      (exec_wordAdd (u := caps n m q) (v := m) rfl (by exact r.len) (by unfold caps data; omega)),
    ⟨⟨⟨r.one,r.len⟩,r.row,r.col,r.val,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,mem⟩

end
end GraphAlgorithms.Electrical.Probe
