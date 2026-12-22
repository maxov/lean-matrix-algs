import Algorithms.Graph.Incidence.Laplacian
import Algorithms.Laplacian.Solve.Theory.SparseFactor
import Algorithms.Matrix.Vector.Kernel

/-! Apply a diagonal plus a graph Laplacian directly from the three
edge arrays and the length-prefixed diagonal. No degree condition is needed. -/
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open MatrixAlgorithms.SparseFactor (system)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w q p v : ℕ} {G : Graph n m} {x d : Vec n} {s : D}

def shiftEntry : Block := .seq (pair 12) <| .seq (.op (.alu .mul 8 ![9,8])) <|
  .seq (loadAt 9 10 4 3) (.op (.alu .add 8 ![8,9]))

theorem shiftEntry_spec (h : Bounds s n) (input : s.regs 12 = .inl q)
    (diag : s.regs 5 = .inl v) (dest : s.regs 4 = .inl p) (left : q+n ≤ p) (right : v+n ≤ p)
    (room : p+n < 2^w) (data : Holds s q x) (values : Holds s v d)
    (image : Holds s p (G.lap *ᵥ x)) :
    ∃ t, Exec w (update shiftEntry) s t (1+(n*13+2)) ∧ Writes w (update shiftEntry) s p n ∧
      Holds t p (system G d *ᵥ x) ∧ Keep s t ∧ Outside s t p n := by
  apply update_spec (b := 8) h dest (by omega) room.le rfl
  intro i a g
  have read := pair_spec ((g.keep 12 (by decide)).trans input) ((g.keep 5 (by decide)).trans diag)
    g.idx (by omega : q+i.val < 2^w) (by omega) ((g.rest _ (by omega)).trans (data i))
    ((g.rest _ (by omega)).trans (values i))
  have cell := (g.rest (p+i.val) (by omega)).trans (image i)
  rw [system,Matrix.add_mulVec,Pi.add_apply,Matrix.mulVec_diagonal]
  unfold shiftEntry
  refine ⟨_,thenDo 4 read <| thenDo 3 (exec_mul (x := d i) (y := x i) rfl rfl) <|
    thenDo 1 (exec_loadFieldAt (a := p) (i := i.val) (by exact (g.keep 4 (by decide)).trans dest)
      (by exact g.idx) (by omega) cell) (exec_add (x := d i*x i) (y := (G.lap *ᵥ x) i) rfl rfl),
    rfl,g.idx,?_,rfl⟩
  intro j hj
  obtain ⟨_,a,b,c,_⟩ := protected_ne hj
  simp [Data.set,loaded,a,b,c]

def addShift : Block := .seq (.op (.alu .wordAdd 5 ![6,2])) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.copy 2 14)) (update shiftEntry)

def shifted : Block := .seq sparseSetup (.seq lapBody addShift)

theorem shifted_spec (G : Graph n m) (d : Vec n) :
    Implements shifted (G.cells ++ vectorEnc.encode (List.ofFn d)) (system G d).mulVecLin
      (fun _ => 17*n+38*m+24) := by
  intro w u q p s x h sp stored vec
  obtain ⟨graph,diag⟩ := MatrixAlgorithms.split (l := G.cells)
    (r := vectorEnc.encode (List.ofFn d)) stored
  obtain ⟨ha,hx,room⟩ := sp
  rw [List.length_append,vector_length] at ha
  obtain ⟨a,start,tab,cursor,rows,mem⟩ := setup (G := G) h ⟨by omega,hx,room⟩ graph vec
  obtain ⟨b,pass,w₁,y,rest⟩ := both_spec (sources G x) (targets G x) tab cursor rows room
  have lap : Holds b p (G.lap *ᵥ x) := by rw [Graph.lap_apply,Graph.transpose_apply]; exact y
  have save (i : Reg) (ok : lapBody.ops.all (fun o => decide (Frame.destination o ≠ some i))) :
      b.regs i = a.regs i :=
    Frame.reg_of_untouched pass i fun o ho => of_decide_eq_true (List.all_eq_true.mp ok o ho)
  let endW := u+COO.weights m+m
  have eq : u+G.cells.length = endW := by
    rw [Graph.cells,COO.triples_length]
    unfold endW COO.height; omega
  rw [eq] at diag
  have one := (save 1 (by decide)).trans tab.ptr.one
  have dim := (save 14 (by decide)).trans rows
  have off := exec_wordAdd (dst := 5) ((save 6 (by decide)).trans tab.ptr.weights)
    ((save 2 (by decide)).trans tab.ptr.len) (by omega : endW < 2^w)
  have ptr := exec_wordAdd (x := b.set 5 (.inl endW)) (a := 5) (b := 1)
    (u := endW) (v := 1) (dst := 5) rfl one (by omega : endW+1 < 2^w)
  let c := (b.set 5 (.inl endW)).set 5 (.inl (endW+1))
  have len := exec_copy (s := c) (a := 14) (dst := 2) (n := n) dim (by omega : n < 2^w)
  let e := c.set 2 (.inl n)
  have before (j : ℕ) (hj : j < p) : e.mem j = s.mem j :=
    (rest _ (.inl hj)).trans (congrFun mem j)
  obtain ⟨t,run,w₂,out,_,frame⟩ := shiftEntry_spec (G := G) (s := e) (n := n) (x := x) (d := d)
    ⟨one,rfl⟩ ((save 12 (by decide)).trans tab.ptr.vec) (v := endW+1) rfl
    ((save 4 (by decide)).trans tab.ptr.dest) hx (by omega) room
    (fun i => (before _ (by omega)).trans (vec i))
    (fun i => (before _ (by omega)).trans ((vector_slice.mp diag).2 i)) lap
  have all := start.within.seq (pass.seq (off.seq (ptr.seq (len.seq run))).within)
  refine ⟨_,all.mono (by dsimp; omega),?_,out,preserves all (show saves shifted from by decide),
    fun i hi => (frame _ hi).trans ((rest _ hi).trans (congrFun mem i))⟩
  exact AtOps.seq start.within (WritesIn.read rfl) (AtOps.seq pass w₁
    (AtOps.seq off.within (WritesIn.read rfl) (AtOps.seq ptr.within (WritesIn.read rfl)
      (AtOps.seq len.within (WritesIn.read rfl) w₂))))

structure Shift (n k : ℕ) extends Network n k where
  diag : Vec n

def shiftedLap : Family Shift where
  cells a := a.graph.cells ++ vectorEnc.encode (List.ofFn a.diag)
  inj := by
    rintro n k ⟨⟨rfl,m,G⟩,d⟩ ⟨⟨_,l,H⟩,e⟩ eq
    change G.cells ++ vectorEnc.encode (List.ofFn d) = H.cells ++ vectorEnc.encode (List.ofFn e) at eq
    have len := congrArg List.length eq
    rw [List.length_append,List.length_append,Graph.cells_length G,Graph.cells_length H,
      vector_length d,vector_length e] at len
    obtain rfl : m = l := by omega
    obtain ⟨g,v⟩ := List.append_inj eq (by rw [Graph.cells_length,Graph.cells_length])
    rw [Graph.cells_inj g,List.ofFn_injective (vectorEnc.injective v)]
  action a := a.square ▸ (system a.graph a.diag).mulVecLin
  cost {n _} a _ := 17*n+38*a.m+24
  code := shifted
  correct := by
    rintro n k ⟨⟨rfl,m,G⟩,d⟩
    exact shifted_spec G d

theorem shifted_work : UniformComputableInO (Application.enc shiftedLap) vectorEnc
    (Application.result shiftedLap) (fun a => a.m+a.a.m) (· + 1)
    (fun a w => Cslib.WordRAM.logWidth 8 (a.extent shiftedLap) ≤ w) :=
  Application.work shiftedLap (c := 38) (by decide) (by decide)
    (fun a => by change 17*a.m+38*a.a.m+24+11 ≤ 38*(a.m+a.a.m+1); omega)

end
end GraphAlgorithms.Edges
