import Algorithms.Graph.Incidence.Layout
import Algorithms.Matrix.RowMajor.ProductKernel

/-! A row-major Laplacian from four scatter passes. Distinct endpoints,
duplicate edges, loops and vanishing weights all use the same program. -/
namespace GraphAlgorithms.LapMatrix
open MatrixAlgorithms MatrixAlgorithms.Dense MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w r c v q p : ℕ} {G : Graph n m} {x : Vec n} {s t : D}

def endpoint (G : Graph n m) (a : Bool) := if a then G.src else G.dst
def ptr (a : Bool) : Reg := if a then 7 else 5
def address (r c : ℕ) (a : Bool) := if a then r else c
def sign (a b : Bool) (y : ℝ) := if a = b then y else -y

def dest (G : Graph n m) (a b : Bool) (i : Fin m) :=
  finProdFinEquiv (endpoint G a i,endpoint G b i)

def part (G : Graph n m) (a b : Bool) :=
  Graph.gather (dest G a b) (fun i => sign a b (G.weight i))

theorem formula (G : Graph n m) :
    flat G.lap = part G true true + part G false false +
      part G true false + part G false true := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [flat_apply,Graph.lap,Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.diagonal_mul, Graph.incidence, Matrix.of_apply, part,
    Graph.gather, dest, Equiv.apply_eq_iff_eq, Prod.mk.injEq, endpoint, sign, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [ite_and]
  split_ifs <;> ring

theorem endpoint_spec (h : Edges.Table G x w r c v q p s) (a : Bool) (i : Fin m) :
    s.regs (ptr a) = .inl (address r c a) ∧
    s.mem (address r c a+i.val) = .inl (endpoint G a i).val ∧ address r c a+m ≤ p ∧
    Protected (ptr a) := by
  cases a
  · exact ⟨h.ptr.cols,h.edges.col i,h.right,by decide⟩
  · exact ⟨h.ptr.rows,h.edges.row i,h.left,by decide⟩

def signed (a b : Bool) : Block :=
  if a = b then .skip else .op (.alu .neg 8 ![8])

theorem signed_spec (a b : Bool) {y : ℝ} (val : s.regs 8 = .inr y) :
    ∃ t, Exec w (signed a b) s t (if a = b then 0 else 1) ∧
      t.regs 8 = .inr (sign a b y) ∧ (∀ i ≠ 8, t.regs i = s.regs i) ∧ t.mem = s.mem := by
  unfold signed sign
  split
  · exact ⟨s,Cslib.Program.Exec.skip,val,fun _ _ => rfl,rfl⟩
  · exact ⟨_,exec_neg val,rfl,fun i h => Function.update_of_ne h _ _,rfl⟩

def entry (a b : Bool) : Block :=
  .seq (loadAt 9 10 (ptr a) 3) <| .seq (loadAt 11 10 (ptr b) 3) <|
  .seq (.op (.alu .wordMul 9 ![14,9])) <| .seq (.op (.alu .wordAdd 9 ![11,9])) <|
  .seq (loadAt 8 10 6 3) (signed a b)

theorem entry_spec (h : Edges.Table G x w r c v q p s) (dim : s.regs 14 = .inl n)
    (room : p+n*n < 2^w) (a b : Bool) (i : Fin m) (idx : s.regs 3 = .inl i.val) :
    ∃ e, Exec w (entry a b) s e (8+(if a = b then 0 else 1)) ∧
      e.regs 9 = .inl (dest G a b i).val ∧ e.regs 8 = .inr (sign a b (G.weight i)) ∧
      e.regs 3 = .inl i.val ∧ Keep s e ∧ e.mem = s.mem := by
  obtain ⟨l,src,hl,_⟩ := endpoint_spec h a i
  obtain ⟨j,dst,hj,k⟩ := endpoint_spec h b i
  let u := endpoint G a i
  let z := endpoint G b i
  have off := offset_lt u z
  have fit : n < 2^w := by nlinarith
  have left := exec_loadWordAt (dst := 9) (tmp := 10) l idx (by omega : address r c a+i.val < 2^w)
    (u.isLt.trans fit) src
  let d := (s.set 10 (.inl (address r c a+i.val))).set 9 (.inl u.val)
  obtain ⟨_,_,ne,ne',_⟩ := protected_ne k
  have right := exec_loadWordAt (s := d) (dst := 11) (tmp := 10) (base := ptr b) (index := 3)
    (a := address r c b) (i := i.val) (by simp [d,Data.set,ne,ne',j]) idx
    (by omega : address r c b+i.val < 2^w) (z.isLt.trans fit) dst
  let e := (d.set 10 (.inl (address r c b+i.val))).set 11 (.inl z.val)
  have mul := exec_wordMul (s := e) (dst := 9) (a := 14) (b := 9) (i := n) (j := u.val)
    dim rfl fit (u.isLt.trans fit) (by omega)
  let f := e.set 9 (.inl (n*u.val))
  have add := exec_wordAdd (x := f) (dst := 9) (a := 11) (b := 9) (u := z.val) (v := n*u.val)
    rfl rfl (by omega : z.val+n*u.val < 2^w)
  let g := f.set 9 (.inl (z.val+n*u.val))
  have hv := h.weight
  have read := exec_loadFieldAt (s := g) (dst := 8) (tmp := 10) (base := 6) (index := 3)
    (a := v) (i := i.val) h.ptr.weights idx (by omega : v+i.val < 2^w) (h.edges.weight i)
  let y := (g.set 10 (.inl (v+i.val))).set 8 (.inr (G.weight i))
  obtain ⟨t,run,val,keep,mem⟩ := signed_spec (w := w) (s := y) a b (y := G.weight i) rfl
  rw [show 8+(if a = b then 0 else 1) = 2+(2+(1+(1+(2+(if a = b then 0 else 1))))) by omega]
  refine ⟨_,left.seq (right.seq (mul.seq (add.seq (read.seq run)))),
    (keep 9 (by decide)).trans rfl,val,(keep 3 (by decide)).trans idx,?_,mem⟩
  intro l hl
  obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hl
  rw [keep l h8]
  simp [y,g,f,e,d,Data.set,h8,h9,h10,h11]

def passTime (m : ℕ) (a b : Bool) := 1+(m*(8+(if a = b then 0 else 1)+7)+2)

theorem pass_spec (h : Edges.Table G x w r c v q p s) (dim : s.regs 14 = .inl n)
    (room : p+n*n < 2^w) (a b : Bool) {y : Vec (n*n)} (data : Holds s p y) :
    ∃ t, Exec w (scatter (entry a b)) s t (passTime m a b) ∧
      Edges.Table G x w r c v q p t ∧ t.regs 14 = .inl n ∧
      Holds t p (y+part G a b) ∧ Outside s t p (n*n) := by
  have pure : readOnly (entry a b) := by cases a <;> cases b <;> rfl
  obtain ⟨t,run,_,out,keep,frame⟩ := scatter_spec (dest G a b) (fun i => sign a b (G.weight i)) y
    h.ptr.toBounds h.ptr.dest (by have := h.left; omega) room.le data pure
    (fun i _ k rest => entry_spec (h.keep k rest) ((k 14 (by decide)).trans dim) room a b i)
  exact ⟨_,run,h.keep keep frame,(keep 14 (by decide)).trans dim,out,frame⟩

def addEdges : Block :=
  .seq (scatter (entry true true)) <| .seq (scatter (entry false false)) <|
  .seq (scatter (entry true false)) (scatter (entry false true))

theorem addEdges_spec (h : Edges.Table G x w r c v q p s) (dim : s.regs 14 = .inl n)
    (room : p+n*n < 2^w) {y : Vec (n*n)} (data : Holds s p y) :
    ∃ t, Exec w addEdges s t (62*m+12) ∧
      Edges.Table G x w r c v q p t ∧ t.regs 14 = .inl n ∧
      Holds t p (y+flat G.lap) ∧ Outside s t p (n*n) := by
  obtain ⟨d,a,g,k,u,f⟩ := pass_spec h dim room true true data
  obtain ⟨e,b,j,l,y',f'⟩ := pass_spec g k room false false u
  obtain ⟨i,c',o,z,x',f''⟩ := pass_spec j l room true false y'
  obtain ⟨t,b',tab,n',out,last⟩ := pass_spec o z room false true x'
  rw [show 62*m+12 = passTime m true true + (passTime m false false +
    (passTime m true false + passTime m false true)) by simp [passTime]; omega]
  rw [formula,← add_assoc y,← add_assoc y,← add_assoc y]
  exact ⟨_,a.seq (b.seq (c'.seq b')),tab,n',out,fun i hi =>
    (last i hi).trans ((f'' i hi).trans ((f' i hi).trans (f i hi)))⟩

end
end GraphAlgorithms.LapMatrix
