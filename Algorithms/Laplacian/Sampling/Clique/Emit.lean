import Algorithms.Laplacian.Elimination.Theory.Star
import Algorithms.Laplacian.Sampling.Quantile.Run
import Algorithms.Graph.Incidence.Layout

/-! Replace each pair of indices in place with its endpoint labels and write
the corresponding weight into a third array. This includes loops and repeats. -/
namespace GraphAlgorithms.Elim.Clique
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n w r c v : ℕ} {a : Star n} {s d t : D}

structure StarData (a : Star n) (r : ℕ) (s : D) : Prop where
  weights : ∃ x, s.regs 15 = .inl x ∧ x+a.input.n ≤ r ∧ Holds s x a.input.w
  labels : ∃ y, s.regs 16 = .inl y ∧ y+a.input.n ≤ r ∧ Indices s y a.ends

abbrev Live (i : Reg) := (i.val < 8 ∧ i ≠ 3) ∨ 15 ≤ i.val
def Kept (s d : D) := ∀ i, Live i → d.regs i = s.regs i

theorem StarData.keep {p k : ℕ} (h : StarData a r s)
    (weights : d.regs 15 = s.regs 15) (labels : d.regs 16 = s.regs 16)
    (mem : Outside s d p k) (le : r ≤ p) {q : ℕ} (hq : r ≤ q) : StarData a q d := by
  obtain ⟨⟨x,hx,lx,X⟩,⟨y,hy,ly,Y⟩⟩ := h
  exact ⟨⟨x,weights.trans hx,by omega,fun i => (mem _ (by omega)).trans (X i)⟩,
    y,labels.trans hy,by omega,fun i => (mem _ (by omega)).trans (Y i)⟩

structure Header (a : Star n) (r c v : ℕ) (s : D) : Prop extends Bounds s a.input.n where
  left : s.regs 6 = .inl r
  right : s.regs 4 = .inl c
  dest : s.regs 7 = .inl v
  data : StarData a r s

def compute : Block :=
  .seq (loadAt 8 14 6 3) <| .seq (loadAt 9 14 4 3) <|
  .seq (loadAt 10 14 15 8) <| .seq (loadAt 11 14 15 9) <|
  .seq (.op (.alu .mul 12 ![10,11])) <| .seq (.op (.alu .add 10 ![10,11])) <|
  .seq (.op (.alu .div 12 ![12,10])) <|
  .seq (loadAt 8 14 16 8) (loadAt 9 14 16 9)

theorem compute_spec (h : Header a r c v s) (hr : r+a.input.n ≤ c) (fit : c+a.input.n < 2^w)
    (wide : n ≤ 2^w) (j : Fin a.input.n) (idx : s.regs 3 = .inl j.val)
    (l : s.mem (r+j.val) = .inl (a.input.pairs j).1.val)
    (b : s.mem (c+j.val) = .inl (a.input.pairs j).2.val) :
    ∃ t, Exec w compute s t 15 ∧ t.regs 8 = .inl (a.edge j).a.val ∧
      t.regs 9 = .inl (a.edge j).b.val ∧ t.regs 12 = .inr (a.edge j).w ∧
      Frame {i | 8 ≤ i.val ∧ i.val ≤ 14} ∅ s t := by
  obtain ⟨x,hx,lx,X⟩ := h.data.weights
  obtain ⟨y,hy,ly,Y⟩ := h.data.labels
  let i := (a.input.pairs j).1
  let k := (a.input.pairs j).2
  let u := a.input.w i
  let z := a.input.w k
  suffices ∃ t, Exec w compute s t 15 ∧ t.regs 8 = .inl (a.edge j).a.val ∧
      t.regs 9 = .inl (a.edge j).b.val ∧ t.regs 12 = .inr (a.edge j).w by
    obtain ⟨t,run,e⟩ := this
    exact ⟨_,run,e.1,e.2.1,e.2.2,Frame.scratch run.within _ (by decide)⟩
  refine ⟨_,thenDo 13 (exec_loadWordAt h.left idx (by omega) (by omega) l) <|
    thenDo 11 (exec_loadWordAt (a := c) (i := j.val) (by exact h.right) (by exact idx)
      (by omega) (by omega) b) <|
    thenDo 9 (exec_loadFieldAt (a := x) (i := i.val) (by exact hx) rfl (by omega) (X i)) <|
    thenDo 7 (exec_loadFieldAt (a := x) (i := k.val) (by exact hx) rfl (by omega) (X k)) <|
    thenDo 6 (exec_mul (x := u) (y := z) rfl rfl) <|
    thenDo 5 (exec_add (x := u) (y := z) rfl rfl) <|
    thenDo 4 (exec_div (x := u*z) (y := u+z) rfl rfl
      (add_pos (a.input.pos i) (a.input.pos k)).ne') <|
    thenDo 2 (exec_loadWordAt (a := y) (i := i.val) (by exact hy) rfl (by omega)
      ((a.ends i).isLt.trans_le wide) (Y i))
    (exec_loadWordAt (a := y) (i := k.val) (by exact hy) rfl (by omega)
      ((a.ends k).isLt.trans_le wide) (Y k)),rfl,rfl,rfl⟩

def output : Block :=
  .seq (storeAt 8 14 6 3) <| .seq (storeAt 9 14 4 3) <|
  .seq (storeAt 12 14 7 3) (.op (.alu .wordAdd 3 ![3,1]))

def put (s : D) (r c v i : ℕ) (e : Edge n) : ℕ → ℕ ⊕ ℝ :=
  Function.update (Function.update (Function.update s.mem (r+i) (.inl e.a.val))
    (c+i) (.inl e.b.val)) (v+i) (.inr e.w)

theorem step (h : Header a r c v s) (hr : r+a.input.n ≤ c) (hc : c+a.input.n ≤ v)
    (fit : v+a.input.n < 2^w) (wide : n ≤ 2^w) (j : Fin a.input.n)
    (idx : s.regs 3 = .inl j.val)
    (l : s.mem (r+j.val) = .inl (a.input.pairs j).1.val)
    (b : s.mem (c+j.val) = .inl (a.input.pairs j).2.val) :
    ∃ t, Exec w (.seq compute output) s t 22 ∧ Kept s t ∧
      t.regs 3 = .inl (j.val+1) ∧ t.mem = put s r c v j.val (a.edge j) := by
  obtain ⟨d,run,A,B,W,f⟩ := compute_spec h hr (by omega : c+a.input.n < 2^w) wide j idx l b
  have base := (f.reg 6 (by decide)).trans h.left
  have col := (f.reg 4 (by decide)).trans h.right
  have val := (f.reg 7 (by decide)).trans h.dest
  have inc := (f.reg 1 (by decide)).trans h.one
  have cur := (f.reg 3 (by decide)).trans idx
  have wa := (a.edge j).a.isLt.trans_le wide
  have wb := (a.edge j).b.isLt.trans_le wide
  refine ⟨_,run.seq (thenDo 5 (exec_storeWordAt base cur (by omega) (by decide) A wa) <|
    thenDo 3 (exec_storeWordAt (a := c) (i := j.val) (by exact col) (by exact cur) (by omega)
      (by decide) (by exact B) wb) <|
    thenDo 1 (exec_storeFieldAt (a := v) (i := j.val) (x := (a.edge j).w)
      (by exact val) (by exact cur) (by omega) (by decide) (by exact W))
      (exec_wordAdd (u := j.val) (v := 1) (by exact cur) (by exact inc) (by omega))),?_,rfl,?_⟩
  · intro i hi
    have facts : ∀ i : Reg, Live i → i ≠ 3 ∧ i ≠ 14 ∧
        i ∉ {j : Reg | 8 ≤ j.val ∧ j.val ≤ 14} := by decide
    obtain ⟨ne,e,ok⟩ := facts i hi
    simp [Data.set,Data.write,ne,e,f.reg i ok]
  simp only [Data.set,Data.write,put,f.mem_eq]

end
end GraphAlgorithms.Elim.Clique
