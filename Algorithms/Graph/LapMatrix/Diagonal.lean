import Algorithms.Graph.LapMatrix.Pass
import Algorithms.Matrix.Elimination.Inverse

namespace GraphAlgorithms.LapMatrix
open MatrixAlgorithms MatrixAlgorithms.Dense MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w r c v q p : ℕ} {G : Graph n m} {x : Vec n} {s t : D}

/-- A unit shift needs no diagonal in the input. In that case x can be the RHS. -/
def shift (unit : Bool) (x : Vec n) : Vec n := if unit then 1 else x

def diagIndex (i : Fin n) := finProdFinEquiv (i,i)

theorem diag_scatter (v : Vec n) :
    scattered diagIndex v 0 = flat (Matrix.diagonal v) := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [flat_apply, Matrix.diagonal_apply]
  simp [scattered,diagIndex,ite_and]
  by_cases h : i = j
  · subst j; rfl
  · simp [h,Ne.symm h]

def readDiag (unit : Bool) : Block :=
  if unit then .op (.const 8 (.rational 1)) else loadAt 8 10 12 3

def diagEntry (unit : Bool) : Block :=
  .seq (.op (.alu .wordMul 9 ![2,3])) <|
  .seq (.op (.alu .wordAdd 9 ![3,9])) (readDiag unit)

theorem diagEntry_spec (unit : Bool) (i : Fin n) (idx : s.regs 3 = .inl i.val)
    (dim : s.regs 2 = .inl n) (vec : s.regs 12 = .inl q) (val : s.mem (q+i.val) = .inr (x i))
    (safe : q+n ≤ p) (fit : p+n*n < 2^w) :
    ∃ t, Exec w (diagEntry unit) s t (2+(if unit then 1 else 2)) ∧
      t.regs 9 = .inl (diagIndex i).val ∧ t.regs 8 = .inr (shift unit x i) ∧
      t.regs 3 = .inl i.val ∧ Keep s t ∧ t.mem = s.mem := by
  have off := offset_lt i i
  have hn : n < 2^w := by omega
  have mul := exec_wordMul (dst := 9) dim idx hn (i.isLt.trans hn) (by omega)
  let d := s.set 9 (.inl (n*i.val))
  have add := exec_wordAdd (x := d) (a := 3) (b := 9) (dst := 9)
    (u := i.val) (v := n*i.val) idx rfl (by omega : i.val+n*i.val < 2^w)
  let e := d.set 9 (.inl (i.val+n*i.val))
  cases unit
  · have read := exec_loadFieldAt (s := e) (dst := 8) (tmp := 10) (base := 12) (index := 3)
      (a := q) (i := i.val) vec idx (by omega : q+i.val < 2^w) val
    refine ⟨_,mul.seq (add.seq read),rfl,rfl,idx,?_,rfl⟩
    intro j hj
    obtain ⟨_,a,b,c,_⟩ := protected_ne hj
    simp [e,d,Data.set,a,b,c]
  · refine ⟨_,mul.seq (add.seq (exec_one (dst := 8))),rfl,rfl,idx,?_,rfl⟩
    intro j hj
    obtain ⟨_,a,b,_,_⟩ := protected_ne hj
    simp [d,Data.set,a,b]

def fillTime (unit : Bool) (n : ℕ) := 4*(n*n)+n*(2+(if unit then 1 else 2)+7)+7

theorem fill_spec (unit : Bool) (head : Bounds s n) (dest : s.regs 4 = .inl p)
    (cur : s.regs 13 = .inl p) (cells : s.regs 14 = .inl (n*n))
    (vec : s.regs 12 = .inl q) (data : Holds s q x) (safe : q+n ≤ p) (room : p+n*n < 2^w) :
    ∃ t, Exec w (zeroScatter (diagEntry unit)) s t (fillTime unit n) ∧
      Writes w (zeroScatter (diagEntry unit)) s p (n*n) ∧
      Holds t p (flat (Matrix.diagonal (shift unit x))) ∧ t.regs 13 = .inl (p+n*n) ∧
      Frame (M := real) {3,8,9,10,11,13} (Set.Ico p (p+n*n)) s t := by
  apply zeroScatter_spec cur cells head.one room
  intro d regs before zero
  rw [← diag_scatter]
  have hd : Bounds d n := ⟨(regs 1 (by decide)).trans head.one,(regs 2 (by decide)).trans head.len⟩
  apply scatter_spec _ _ _ hd ((regs 4 (by decide)).trans dest) (by omega) room.le zero
    (by cases unit <;> rfl)
  intro i e keep rest idx
  exact diagEntry_spec unit i idx ((keep 2 (by decide)).trans hd.len)
    ((keep 12 (by decide)).trans ((regs 12 (by decide)).trans vec))
    ((rest _ (by omega)).trans ((before _ (by omega)).trans (data i))) safe room

def setup : Block := .seq (.op (.copy 20 2)) <| .seq (.op (.copy 2 14)) <|
  .seq (.op (.alu .wordMul 14 ![2,2])) (.op (.copy 13 4))

def diagonal (unit : Bool) : Block :=
  .seq setup <| .seq (zeroScatter (diagEntry unit)) <|
  .seq (.op (.copy 14 2)) (.op (.copy 2 20))

theorem diagonal_spec (unit : Bool) (h : Edges.Table G x w r c v q p s)
    (dim : s.regs 14 = .inl n) (room : p+n*n < 2^w) :
    ∃ t, Exec w (diagonal unit) s t (fillTime unit n+6) ∧
      Edges.Table G x w r c v q p t ∧ t.regs 14 = .inl n ∧
      Holds t p (flat (Matrix.diagonal (shift unit x))) ∧ Outside s t p (n*n) := by
  have hm : m < 2^w := by have := h.left; omega
  have hn : n < 2^w := by have := h.vector; omega
  have init : ∃ d, Exec w setup s d 4 ∧ Bounds d n ∧ d.regs 4 = .inl p ∧
      d.regs 13 = .inl p ∧ d.regs 14 = .inl (n*n) ∧ d.regs 12 = .inl q ∧
      d.regs 20 = .inl m ∧ d.mem = s.mem := by
    unfold setup
    refine ⟨_,thenDo 3 (exec_copy h.ptr.len hm) <| thenDo 2 (exec_copy (by exact dim) hn) <|
      thenDo 1 (exec_wordMul (i := n) (j := n) rfl rfl hn hn (by omega))
        (exec_copy (by exact h.ptr.dest) h.fit),
      ⟨h.ptr.one,rfl⟩,h.ptr.dest,rfl,rfl,h.ptr.vec,rfl,rfl⟩
  obtain ⟨d,start,hd,dest,cur,cells,vec,edges,mem⟩ := init
  obtain ⟨e,fill,_,out,_,frame⟩ := fill_spec unit hd dest cur cells vec (x := x)
    (fun i => (congrFun mem _).trans (h.data i)) h.vector room
  have rows := exec_copy (dst := 14) ((frame.reg 2 (by decide)).trans hd.len) hn
  have count := exec_copy (s := e.set 14 (.inl n)) (dst := 2) (a := 20)
    ((frame.reg 20 (by decide)).trans edges) hm
  let t := (e.set 14 (.inl n)).set 2 (.inl m)
  have run : Exec w (diagonal unit) s t (fillTime unit n+6) := by
    rw [show fillTime unit n+6 = 4+(fillTime unit n+(1+1)) by omega]
    exact start.seq (fill.seq (rows.seq count))
  have rest : Outside s t p (n*n) := fun i hi =>
    (frame.mem _ (by simp; omega)).trans (congrFun mem i)
  have ptr : COO.Pointers t m r c v q p :=
    ⟨⟨(frame.reg 1 (by decide)).trans hd.one,rfl⟩,
      (Frame.saved run.within 7 (by cases unit <;> decide)).trans h.ptr.rows,
      (Frame.saved run.within 5 (by cases unit <;> decide)).trans h.ptr.cols,
      (Frame.saved run.within 6 (by cases unit <;> decide)).trans h.ptr.weights,
      (frame.reg 12 (by decide)).trans vec,(frame.reg 4 (by decide)).trans dest⟩
  exact ⟨_,run,⟨ptr,h.edges.keep rest h.left h.right h.weight,
    fun i => (rest _ (by have := h.vector; omega)).trans (h.data i),
    h.left,h.right,h.weight,h.vector,h.fit⟩,rfl,fun i => out i,rest⟩

def build (unit : Bool) : Block := .seq (diagonal unit) addEdges
def cost (unit : Bool) (n m : ℕ) := fillTime unit n+6+(62*m+12)

theorem build_spec (unit : Bool) (h : Edges.Table G x w r c v q p s)
    (dim : s.regs 14 = .inl n) (room : p+n*n < 2^w) :
    ∃ t, Exec w (build unit) s t (cost unit n m) ∧
      Edges.Table G x w r c v q p t ∧ t.regs 14 = .inl n ∧
      Holds t p (flat (Matrix.diagonal (shift unit x) + G.lap)) ∧ Outside s t p (n*n) := by
  obtain ⟨d,start,g,k,init,frame⟩ := diagonal_spec unit h dim room
  obtain ⟨t,add,tab,rows,out,rest⟩ := addEdges_spec g k room init
  exact ⟨_,start.seq add,tab,rows,out,fun i hi => (rest _ hi).trans (frame _ hi)⟩

end
end GraphAlgorithms.LapMatrix
