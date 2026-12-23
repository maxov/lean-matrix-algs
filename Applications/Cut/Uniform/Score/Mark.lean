import Applications.Cut.Uniform.Score.Listed

/-! Move the indices out of the way, clear the result vector and
scatter one at every listed vertex. Distinctness is needed only to
identify these multiplicities with the cut indicator. -/
namespace UniformCut.RAM.Listed
open GraphAlgorithms MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable (z : Listed) {w : ℕ} {s : D}

def setup : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 2 0)) <|
  .seq (.op (.const 13 (.word 3))) <| .seq (.op (.alu .wordMul 13 ![2,13])) <|
  .seq (.op (.alu .wordAdd 13 ![13,1])) <| .seq (.op (.load 14 13)) <|
  .seq (.op (.alu .wordAdd 13 ![13,1])) <| .seq (.op (.load 2 13)) <|
  .seq (.op (.alu .wordAdd 5 ![13,1])) <| .seq (.op (.alu .wordAdd 4 ![13,14]))
    (.op (.copy 7 4))

structure Located (s : D) : Prop extends Bounds s z.side.val.length where
  cur : s.regs 13 = .inl z.base
  num : s.regs 14 = .inl z.n
  src : s.regs 5 = .inl (z.base+1)
  dst : s.regs 4 = .inl z.scratch
  keys : s.regs 7 = .inl z.scratch

theorem setup_spec (zero : s.regs 0 = .inl 0)
    (num : s.mem 0 = .inl z.m) (rows : s.mem (z.m*3+1) = .inl z.n)
    (len : s.mem z.base = .inl z.side.val.length) (room : z.scratch+3 ≤ 2^w) :
    ∃ d, Exec w setup s d 11 ∧ z.Located d ∧ d.mem = s.mem := by
  have start : z.base = z.m*3+2 := rfl
  have endPtr : z.scratch = z.base+z.n := rfl
  have small := z.small
  unfold setup
  refine ⟨_,thenDo 10 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 9 (exec_read (a := 0) (v := .inl z.m) (by exact zero) num (Nat.two_pow_pos w)
      (decide_eq_true (show z.m < 2^w by omega))) <|
    thenDo 8 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 7 (exec_wordMul (i := z.m) (j := 3) rfl rfl (by omega) (by omega) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := z.m*3) (v := 1) rfl rfl (by omega)) <|
    thenDo 5 (exec_read (a := z.m*3+1) (v := .inl z.n) rfl rows (by omega)
      (decide_eq_true (show z.n < 2^w by omega))) <|
    thenDo 4 (exec_wordAdd (u := z.m*3+1) (v := 1) rfl rfl (by omega)) <|
    thenDo 3 (exec_read (a := z.base) (v := .inl z.side.val.length) rfl len (by omega)
      (decide_eq_true (show z.side.val.length < 2^w by omega))) <|
    thenDo 2 (exec_wordAdd (u := z.base) (v := 1) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := z.base) (v := z.n) rfl rfl (by omega))
      (exec_copy (n := z.scratch) rfl (by omega)),⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem marked :
    scattered z.side.val.get (fun _ => 1) 0 = Cut.indicator z.side.val.toFinset := by
  funext i
  have h := Game.point z.side.val (fun _ => (1:ℝ)) i z.side.property.1
  rw [CutCertificate.total_get] at h
  simpa [scattered,Cut.indicator] using h

def point : Block := .seq (loadAt 9 10 7 3) (.op (.const 8 (.rational 1)))

theorem scatter_marks (head : Bounds s z.side.val.length) (cur : s.regs 13 = .inl z.base)
    (num : s.regs 14 = .inl z.n) (dst : s.regs 4 = .inl z.base) (keys : s.regs 7 = .inl z.scratch)
    (data : Indices s z.scratch z.side.val.get) (room : z.scratch+3 ≤ 2^w)
    (space : z.scratch+z.side.val.length ≤ 2^w) :
    ∃ t, ExecWithin w (zeroScatter point) s t (4*z.n+z.side.val.length*10+7) ∧
      Holds t z.base (Cut.indicator z.side.val.toFinset) ∧
      t.regs 13 = .inl z.scratch ∧ Outside s t z.base z.n := by
  have endPtr : z.scratch = z.base+z.n := rfl
  have small := z.small
  have run := zeroScatter_spec (element := point) (b := z.side.val.length*10)
    (result := Cut.indicator z.side.val.toFinset) cur num head.one (by omega : z.base+z.n < 2^w)
  have exec := run (by
    intro d regs frame zeros
    rw [← z.marked]
    apply scatter_spec (b := 3) _ _ _ ⟨(regs 1 (by decide)).trans head.one,
      (regs 2 (by decide)).trans head.len⟩ ((regs 4 (by decide)).trans dst)
      (by omega) (by omega) zeros rfl
    intro j e keep rest idx
    have read := exec_loadWordAt (dst := 9) (tmp := 10)
      ((keep 7 (by decide)).trans ((regs 7 (by decide)).trans keys)) idx
      (by omega : z.scratch+j.val < 2^w) (by omega : (z.side.val.get j).val < 2^w)
      ((rest _ (by omega)).trans ((frame _ (by omega)).trans (data j)))
    refine ⟨_,read.seq (exec_one (dst := 8)),rfl,rfl,idx,?_,rfl⟩
    intro l hl
    obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hl
    simp [Data.set,h8,h9,h10])
  obtain ⟨t,r,_,out,p,fr⟩ := exec
  exact ⟨_,r.within,out,p,fun i hi => fr.mem i (by simp; omega)⟩

def mark : Block :=
  .seq setup <| .seq (copy 5) <| .seq (.op (.copy 4 13)) <|
    .seq (zeroScatter point) (.op (.copy 11 13))

/-- Output begins at the former list header. Since the side is proper,
the original list ends before the temporary copy begins. -/
theorem mark_spec (zero : s.regs 0 = .inl 0) (stored : OutputsSlice s.mem 0 (enc.encode z))
    (room : z.scratch+3 ≤ 2^w) (space : z.scratch+z.side.val.length ≤ 2^w) :
    ∃ t, ExecWithin w mark s t (4*z.n+17*z.side.val.length+23) ∧
      OutputsSlice t.mem 0 z.target.cells ∧ t.regs 11 = .inl z.scratch ∧
      Outside s t z.base (z.n+z.side.val.length) := by
  obtain ⟨num,rows,len,data,cells⟩ := z.unpack stored
  obtain ⟨d,run,h,mem⟩ := z.setup_spec zero num rows len room
  have small := z.small
  have endPtr : z.scratch = z.base+z.n := rfl
  have basePtr : z.base = z.m*3+2 := rfl
  obtain ⟨e,moved,_,indices,keep,frame⟩ := copy_spec (z := fun i => .inl (z.side.val.get i).val)
    h.toBounds h.dst h.src (by decide) (by omega : z.side.val.length < 2^w)
    space (by omega) (.inl (by omega)) (fun i => (congrFun mem _).trans (data i))
    (fun i => decide_eq_true (show (z.side.val.get i).val < 2^w by omega))
  have move := exec_copy (dst := 4) ((keep 13 (by decide)).trans h.cur) (by omega : z.base < 2^w)
  let f := e.set 4 (.inl z.base)
  obtain ⟨g,scan,vec,ptr,rest⟩ := z.scatter_marks (s := f)
    ⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len⟩
    ((keep 13 (by decide)).trans h.cur) ((keep 14 (by decide)).trans h.num)
    rfl ((keep 7 (by decide)).trans h.keys) indices room space
  have ret := exec_copy (dst := 11) ptr (by omega : z.scratch < 2^w)
  have safe : Outside s g z.base (z.n+z.side.val.length) := fun j hj =>
    (rest j (by omega)).trans ((frame j (by omega)).trans (congrFun mem j))
  have extent := z.extent
  have out := z.packed (s := g) (keepSlice cells (fun i hi => safe _ (by omega)))
    ((safe _ (by omega)).trans rows) vec
  exact ⟨_,(run.within.seq (moved.within.seq (move.within.seq (scan.seq ret.within)))).mono
    (by omega),out,rfl,fun j hj => safe j hj⟩

end
end UniformCut.RAM.Listed
