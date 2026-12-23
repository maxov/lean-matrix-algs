import Algorithms.Matrix.Sparse.Layout
import Algorithms.Graph.LapMatrix.Diagonal

namespace GraphAlgorithms.LapMatrix
open MatrixAlgorithms MatrixAlgorithms.Dense MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w r c v q p : ℕ} {G : Graph n m} {x : Vec n} {s t : D}

structure Request where
  n : ℕ
  m : ℕ
  G : Graph n m
  x : Vec n

def enc : ValueEncoding real Request :=
  (encProd COO.triplesEnc vectorEnc).comap (fun a => (a.G.coords.triples,List.ofFn a.x)) (by
    rintro ⟨n,m,G,x⟩ ⟨r,l,H,y⟩ h
    obtain ⟨g,hx⟩ := Prod.mk.inj h
    have hn : n = r := by simpa using congrArg List.length hx
    have hm : m = l := by simpa [COO.triples] using congrArg (fun t => t.2.2.length) g
    subst r l
    rw [show G = H from Graph.cells_inj (congrArg COO.triplesEnc.encode g),show x = y from List.ofFn_injective hx])

abbrev stop (n m : ℕ) := COO.width m+n

theorem length (a : Request) : (enc.encode a).length = stop a.n a.m := by
  change (a.G.cells ++ vectorEnc.encode (List.ofFn a.x)).length = _
  rw [List.length_append,Graph.cells,COO.triples_length,vector_length]
  unfold stop COO.width
  omega

theorem unpack {a : Request} (stored : OutputsSlice s.mem 0 (enc.encode a)) :
    s.mem 0 = .inl a.m ∧ COO.Arrays s 1 (COO.columns a.m) (COO.weights a.m) a.G.coords ∧
    s.mem (COO.height a.m) = .inl a.n ∧ Holds s (COO.width a.m) a.x := by
  obtain ⟨cells,vec⟩ := MatrixAlgorithms.split (l := a.G.cells)
    (r := vectorEnc.encode (List.ofFn a.x)) stored
  obtain ⟨len,mat⟩ := COO.unpack_arrays (A := a.G.coords) cells
  simp only [zero_add] at mat
  rw [zero_add,Graph.cells,COO.triples_length] at vec
  exact ⟨len,mat,vector_slice.mp vec⟩

/-- The optional second vector is another length-prefixed input. When the
shift is one, the first vector is itself the right-hand side. -/
def rhs (unit : Bool) (n m : ℕ) := if unit then COO.width m else stop n m+1
abbrev start (unit : Bool) (n m : ℕ) := rhs unit n m+n

def selectRhs (unit : Bool) : Block :=
  if unit then .op (.copy 15 12) else
    .seq (.op (.alu .wordAdd 15 ![12,14])) (.op (.alu .wordAdd 15 ![15,1]))

def locate (unit : Bool) : Block :=
  .seq COO.locate <| .seq (.op (.load 14 14)) <|
  .seq (selectRhs unit) (.op (.alu .wordAdd 4 ![15,14]))

abbrev price (unit : Bool) := if unit then 13 else 14

abbrev Table (a : Request) (w p : ℕ) (s : D) :=
  Edges.Table a.G a.x w 1 (COO.columns a.m) (COO.weights a.m) (COO.width a.m) p s

theorem positions (unit : Bool) (n m : ℕ) :
    1+m ≤ start unit n m ∧ COO.columns m+m ≤ start unit n m ∧
    COO.weights m+m ≤ start unit n m ∧ stop n m ≤ start unit n m := by
  cases unit <;> unfold start rhs stop COO.width COO.height COO.weights COO.columns <;>
    simp <;> omega

theorem locate_spec (unit : Bool) {a : Request} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (enc.encode a)) (fit : start unit a.n a.m < 2^w) :
    ∃ t, Exec w (locate unit) s t (price unit) ∧ Table a w (start unit a.n a.m) t ∧
      t.regs 14 = .inl a.n ∧ t.regs 15 = .inl (rhs unit a.n a.m) ∧ t.mem = s.mem := by
  obtain ⟨len,mat,num,x⟩ := unpack stored
  obtain ⟨hr,hc,hv,hx⟩ := positions unit a.n a.m
  unfold stop at hx
  have wf : COO.width a.m < 2^w := by omega
  obtain ⟨d,run,g,mem⟩ := COO.locate_spec zero len wf
  have load := exec_read (dst := 14) g.h ((congrFun mem _).trans num)
    (by unfold COO.width at wf; omega : COO.height a.m < 2^w)
    (decide_eq_true (show a.n < 2^w by omega))
  have before := mat.keep (d := d) (len := a.n) (p := start unit a.n a.m)
    (fun j _ => congrFun mem j) hr hc hv
  let u := d.set 14 (.inl a.n)
  have point : ∃ t, Exec w (selectRhs unit) u t
        (if unit then 1 else 2) ∧ t = u.set 15 (.inl (rhs unit a.n a.m)) := by
    cases unit
    · have next : stop a.n a.m+1 < 2^w := by simp [start,rhs] at fit; omega
      have add := exec_wordAdd (x := u) (dst := 15) (a := 12) (b := 14) (u := COO.width a.m)
        (v := a.n) g.w rfl (by omega : COO.width a.m+a.n < 2^w)
      refine ⟨_,add.seq (exec_wordAdd (dst := 15) (a := 15) (b := 1)
        (u := stop a.n a.m) (v := 1) rfl g.one next),?_⟩
      simp [Data.set,rhs,stop]
    · exact ⟨_,exec_copy (s := u) (dst := 15) (a := 12) g.w wf,rfl⟩
  obtain ⟨_,move,rfl⟩ := point
  have dest := exec_wordAdd (x := u.set 15 (.inl (rhs unit a.n a.m))) (a := 15)
    (b := 14) (dst := 4) (u := rhs unit a.n a.m) (v := a.n) rfl rfl fit
  rw [show price unit = 10+(1+((if unit then 1 else 2)+1)) by cases unit <;> rfl]
  exact ⟨_,run.seq (load.seq (move.seq dest)),
    ⟨⟨⟨g.one,g.len⟩,g.row,g.col,g.val,g.w,rfl⟩,⟨before.row,before.col,before.weight⟩,
      fun i => (congrFun mem _).trans (x i),hr,hc,hv,hx,fit⟩,rfl,rfl,mem⟩

def matrix (unit : Bool) (a : Request) :=
  Matrix.diagonal (shift unit a.x) + a.G.lap

def prepare (unit : Bool) : Block :=
  .seq (locate unit) <| .seq (build unit) <|
  .seq (.op (.alu .wordMul 2 ![14,14])) <| .seq (.op (.copy 5 4))
    (.op (.alu .wordAdd 6 ![5,2]))

def assembleTime (unit : Bool) (n m : ℕ) := price unit + (cost unit n m+3)

abbrev destInv (unit : Bool) (n m : ℕ) := start unit n m+n*n

theorem prepare_spec (unit : Bool) {a : Request} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (enc.encode a)) (fit : destInv unit a.n a.m < 2^w) :
    ∃ t, Exec w (prepare unit) s t (assembleTime unit a.n a.m) ∧
      Elimination.Input a.n (start unit a.n a.m) (destInv unit a.n a.m) t ∧
      t.regs 15 = .inl (rhs unit a.n a.m) ∧
      Holds t (start unit a.n a.m) (flat (matrix unit a)) ∧
      Outside s t (start unit a.n a.m) (a.n*a.n) := by
  unfold destInv at fit
  obtain ⟨d,init,tab,dim,vec,mem⟩ := locate_spec unit zero stored
    (by omega : start unit a.n a.m < 2^w)
  obtain ⟨e,run,h,rows,out,rest⟩ := build_spec unit tab dim fit
  have ptr := (Frame.saved run.within 15 (by cases unit <;> decide)).trans vec
  have hn : a.n < 2^w := by have := h.vector; omega
  unfold prepare assembleTime
  exact ⟨_,init.seq (run.seq (thenDo 2 (exec_wordMul rows rows hn hn (by omega)) <|
    thenDo 1 (exec_copy (by exact h.ptr.dest) h.fit)
      (exec_wordAdd (u := start unit a.n a.m) (v := a.n*a.n) rfl rfl fit))),
    ⟨⟨h.ptr.one,rfl⟩,rfl,rfl,rows⟩,ptr,fun i => out i,
    fun i hi => (rest _ hi).trans (congrFun mem _)⟩

end
end GraphAlgorithms.LapMatrix
