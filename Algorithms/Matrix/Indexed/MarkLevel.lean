import Algorithms.Matrix.Indexed.Mark

/-! Reuse one scratch buffer for a sequence of weighted group tests. -/
namespace MatrixAlgorithms.Indexed.Mark
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {m n p q r w h : ℕ} {s t : D} {index : Fin m → Fin n} {cap total : Vec n}
    {flags weights : Vec m} {K : ℝ}

structure Level (m : ℕ) where
  n : ℕ
  index : Fin m → Fin n
  cap : Vec n
  bound : n ≤ m

def fields (x : Vec m) : Cells := List.ofFn (fun i => .inr (x i))

theorem holds_fields (a : OutputsSlice s.mem p (fields weights)) : Holds s p weights :=
  fun i => by simpa [fields] using a i.val (by simp [fields])

def Level.cells (l : Level m) : Cells :=
  .inl l.n :: (List.ofFn (fun i => Sum.inl (β := ℝ) (l.index i).val) ++ fields l.cap)

@[simp] theorem Level.length (l : Level m) : l.cells.length = m+l.n+1 := by
  simp [cells,fields]

def Level.apply (weights : Vec m) (K : ℝ) (flags : Vec m) (l : Level m) : Vec m :=
  mark l.index (scattered l.index weights 0) l.cap K flags

structure Context (w r p : ℕ) (weights flags : Vec m) (K : ℝ) (s : D) : Prop where
  head : Bounds s m
  ptr : s.regs 6 = .inl (3+m)
  cur : s.regs 7 = .inl p
  stop : s.regs 12 = .inl r
  scale : s.regs 16 = .inr K
  unit : s.regs 17 = .inr 1
  ret : s.regs 18 = .inl 2
  len : s.mem 2 = .inl m
  data : Holds s 3 flags
  input : Holds s (3+m) weights
  sep : 3+m+m ≤ p
  fit : r+m < 2^w

def prepare : Block :=
  .seq (.op (.load 14 7)) <| .seq (.op (.alu .wordAdd 7 ![7,1])) <|
  .seq (.op (.alu .wordAdd 15 ![7,2])) <| .seq (.op (.copy 4 12)) (.op (.copy 13 12))

variable {l : Level m}

theorem prepare_spec (a : Context w r p weights flags K s)
    (n : s.mem p = .inl l.n) (room : p+l.cells.length ≤ r) :
    ∃ d, Exec w prepare s d 5 ∧ d.regs 14 = .inl l.n ∧ d.regs 7 = .inl (p+1) ∧
      d.regs 15 = .inl (p+1+m) ∧ d.regs 4 = .inl r ∧ d.regs 13 = .inl r ∧
      Frame (M := real) {4,7,13,14,15} ∅ s d := by
  rw [Level.length] at room
  have := a.fit
  have load := exec_read (dst := 14) a.cur n (by omega : p < 2^w)
    (decide_eq_true (show l.n < 2^w by omega))
  let b := s.set 14 (.inl l.n)
  have inc := exec_wordAdd (x := b) (dst := 7) (a := 7) (b := 1) (u := p) (v := 1)
    a.cur a.head.one (by omega : p+1 < 2^w)
  let c := b.set 7 (.inl (p+1))
  have cap := exec_wordAdd (x := c) (dst := 15) (a := 7) (b := 2) (u := p+1) (v := m)
    rfl a.head.len (by omega : p+1+m < 2^w)
  let d := c.set 15 (.inl (p+1+m))
  have ptr := exec_copy (s := d) (dst := 4) (a := 12) (n := r) a.stop (by omega : r < 2^w)
  have cur := exec_copy (s := d.set 4 (.inl r)) (dst := 13) (a := 12) (n := r)
    a.stop (by omega : r < 2^w)
  have run : Exec w prepare s _ 5 := load.seq (inc.seq (cap.seq (ptr.seq cur)))
  exact ⟨_,run,rfl,rfl,rfl,rfl,rfl,Frame.scratch run.within _ (by decide)⟩


def advance : Block :=
  .seq prepare <| .seq (zeroScatter (.seq (loadAt 9 10 7 3) (loadAt 8 10 6 3))) <|
  .seq (.op (.alu .wordAdd 4 ![18,1])) <| .seq (update checkKey) (.op (.alu .wordAdd 7 ![15,14]))

theorem advance_spec (a : Context w r p weights flags K s)
    (data : OutputsSlice s.mem p l.cells) (room : p+l.cells.length ≤ r) :
    ∃ t, Exec w advance s t (17+27*m+4*l.n) ∧
      Context w r (p+l.cells.length) weights (Level.apply weights K flags l) K t ∧
      ∀ j, p ≤ j → j < r → t.mem j = s.mem j := by
  have := a.fit
  have sep := a.sep
  have size := l.bound
  rw [Level.cells,outputsSlice_cons] at data
  obtain ⟨indices,values⟩ := splitCells data.2
  rw [List.length_ofFn] at values
  have ids : Indices s (p+1) l.index := fun i => by simpa using indices i.val (by simp)
  obtain ⟨d,prep,n,key,cap,ptr,cur,fr⟩ := prepare_spec a data.1 room
  rw [Level.length] at room
  have one := (fr.reg 1 (by decide)).trans a.head.one
  have len := (fr.reg 2 (by decide)).trans a.head.len
  have wt := (fr.reg 6 (by decide)).trans a.ptr
  obtain ⟨e,scatter,_,sums,_,f⟩ := zeroScatter_spec
    (element := .seq (loadAt 9 10 7 3) (loadAt 8 10 6 3))
    (result := scattered l.index weights 0) (b := m*11) cur n one (by omega : r+l.n < 2^w)
    (by
      intro z regs rest zeros
      exact scatterAdd_spec (index := l.index) (v := weights) (p := r) (q := 3+m) (r := p+1)
        ⟨(regs 1 (by decide)).trans one,(regs 2 (by decide)).trans len⟩
        ((regs 4 (by decide)).trans ptr) ((regs 6 (by decide)).trans wt)
        ((regs 7 (by decide)).trans key) (by omega) (by omega) (by omega) (by omega)
        (.inl (by omega)) (.inl (by omega)) zeros
        (fun i => (rest _ (by omega)).trans ((congrFun fr.mem_eq _).trans (a.input i)))
        (fun i => (rest _ (by omega)).trans ((congrFun fr.mem_eq _).trans (ids i))))
  have mem (j) (lt : j < r) : e.mem j = s.mem j :=
    (f.mem j (by simp; omega)).trans (congrFun fr.mem_eq _)
  have ret := (f.reg 18 (by decide)).trans ((fr.reg 18 (by decide)).trans a.ret)
  have one' := (f.reg 1 (by decide)).trans one
  have len' := (f.reg 2 (by decide)).trans len
  have scale := (f.reg 16 (by decide)).trans ((fr.reg 16 (by decide)).trans a.scale)
  have unit := (f.reg 17 (by decide)).trans ((fr.reg 17 (by decide)).trans a.unit)
  have stop := (f.reg 12 (by decide)).trans ((fr.reg 12 (by decide)).trans a.stop)
  have dest := exec_wordAdd (dst := 4) ret one' (by omega : 2+1 < 2^w)
  let x := e.set 4 (.inl 3)
  obtain ⟨y,pass,out,keep,rest⟩ := mark_spec (s := x) (p := 3) (q := p+1)
    (flags := flags) (cap := l.cap) (total := scattered l.index weights 0) (index := l.index)
    (r := r) (h := p+1+m) (K := K) ⟨one',len'⟩ ((f.reg 7 (by decide)).trans key) rfl
    stop ((f.reg 15 (by decide)).trans cap) scale unit
    (by omega) (by omega) (by omega) (by omega : r+l.n < 2^w)
    (fun i => (mem _ (by omega)).trans (a.data i))
    (fun i => (mem _ (by omega)).trans (ids i)) sums
    (fun i => (mem _ (by omega)).trans (holds_fields values i))
  have next := exec_wordAdd (x := y) (dst := 7) (a := 15) (b := 14) (u := p+1+m) (v := l.n)
    ((keep 15 (by decide)).trans ((f.reg 15 (by decide)).trans cap))
    ((keep 14 (by decide)).trans ((f.reg 14 (by decide)).trans n))
    (by omega : p+1+m+l.n < 2^w)
  refine ⟨y.set 7 (.inl (p+1+m+l.n)),?_,⟨⟨(keep 1 (by decide)).trans one',(keep 2 (by decide)).trans len'⟩,
    (keep 6 (by decide)).trans ((f.reg 6 (by decide)).trans wt),?_,
    (keep 12 (by decide)).trans stop,(keep 16 (by decide)).trans scale,
    (keep 17 (by decide)).trans unit,(keep 18 (by decide)).trans ret,
    (rest _ (by omega)).trans ((mem _ (by omega)).trans a.len),out,
    fun i => (rest _ (by omega)).trans ((mem _ (by omega)).trans (a.input i)),
    by omega,a.fit⟩,fun j lo hi => (rest _ (by omega)).trans (mem _ hi)⟩
  · rw [show 17+27*m+4*l.n = 5+(4*l.n+m*11+7+(1+(1+(m*16+2)+1))) by omega]
    exact prep.seq (scatter.seq (dest.seq (pass.seq next)))
  · rw [Level.length,show p+(m+l.n+1) = p+1+m+l.n by omega]
    rfl

end
end MatrixAlgorithms.Indexed.Mark
