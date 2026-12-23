import Algorithms.Matrix.Operator.Basic

/-! Link a linear map at different sites without specializing the block
to any dimensions or addresses. Four moves marshal the arguments. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {m n p q u w : ℕ} {s t d : D} {a : Cells} {x : Vec n} {code : Block}
    {A : Vec n →ₗ[ℝ] Vec m} {cost : Vec n → ℕ}

theorem Preserves.trans (h : Preserves s t) (g : Preserves t d) : Preserves s d :=
  fun i hi => (g i hi).trans (h i hi)

structure Header (s : D) (m : ℕ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  rows : s.regs 14 = .inl m

theorem Header.keep (h : Header s m) (k : Preserves s t) : Header t m :=
  ⟨(k 0 (by decide)).trans h.zero, (k 1 (by decide)).trans h.one, (k 14 (by decide)).trans h.rows⟩

def point (cols src dst : Reg) : Block :=
  .seq (.op (.copy 2 cols)) <| .seq (.op (.copy 5 src)) (.op (.copy 4 dst))

def invoke (op : Block) (cols mat src dst : Reg) : Block :=
  .seq (point cols src dst) (.seq (.op (.copy 7 mat)) op)

theorem point_spec {cols src dst : Reg} (h : Header s m)
    (hn : s.regs cols = .inl n) (hx : s.regs src = .inl q) (hy : s.regs dst = .inl u)
    (xs : Live src) (yd : Live dst) (nw : n < 2^w) (qw : q < 2^w) (uw : u < 2^w) :
    ∃ t, Exec w (point cols src dst) s t 3 ∧ Bounds t n ∧ t.regs 5 = .inl q ∧
      t.regs 4 = .inl u ∧ Preserves s t ∧ t.mem = s.mem := by
  have start := exec_copy (dst := 2) hn nw
  have second := exec_copy (s := s.set 2 (.inl n)) (dst := 5) (a := src)
    (by simp [Data.set, show src ≠ 2 by rintro rfl; revert xs; decide, hx]) qw
  have third := exec_copy (s := (s.set 2 (.inl n)).set 5 (.inl q)) (dst := 4) (a := dst)
    (by simp [Data.set, show dst ≠ 2 by rintro rfl; revert yd; decide,
      show dst ≠ 5 by rintro rfl; revert yd; decide, hy]) uw
  have run := start.seq (second.seq third)
  exact ⟨_,run,⟨h.one,rfl⟩,rfl,rfl,preserves run.within rfl,rfl⟩

theorem Implements.invoke_spec {cols mat src dst : Reg} (op : Implements code a A cost)
    (h : Header s m) (hn : s.regs cols = .inl n) (ha : s.regs mat = .inl p)
    (hx : s.regs src = .inl q) (hy : s.regs dst = .inl u)
    (ma : Live mat) (xs : Live src) (yd : Live dst) (sp : Space w m n p q u a)
    (data : OutputsSlice s.mem p a) (vec : Holds s q x) :
    ∃ t, ExecWithin w (invoke code cols mat src dst) s t (4+cost x) ∧
      Writes w (invoke code cols mat src dst) s u m ∧
      Holds t u (A x) ∧ Preserves s t ∧ Outside s t u m := by
  have pa := sp.mat
  have srcfit := sp.vec
  have room := sp.room
  obtain ⟨d,start,bounds,src',dst',saved,mem⟩ := point_spec h hn hx hy xs yd
    (by omega : n < 2^w) (by omega) (by omega)
  have move := exec_copy (dst := 7) ((saved _ ma).trans ha) (by omega : p < 2^w)
  have h' := h.keep saved
  have args : Args (d.set 7 (.inl p)) m n p q u :=
    ⟨⟨bounds.one,bounds.len⟩,h'.zero,h'.rows,rfl,src',dst'⟩
  obtain ⟨t,run,confined,out,keep,rest⟩ := op (x := x) args sp (by exact mem.symm ▸ data)
    (fun i => (congrFun mem _).trans (vec i))
  exact ⟨t,(start.within.seq (move.within.seq run)).mono (by omega),
    AtOps.seq start.within (WritesIn.read rfl) (AtOps.seq move.within (WritesIn.read rfl) confined),out,
    saved.trans ((preserves move.within rfl).trans keep), fun i hi => (rest i hi).trans (congrFun mem _)⟩

section Square

variable {B C : Vec n →ₗ[ℝ] Vec n} {r v : ℕ} {b : Cells} {next : Block} {price : Vec n → ℕ}

/-- Both matrices may be sparse. Only the intermediate and result ranges
can change, and the second query is charged on the actual intermediate. -/
theorem compose (first : Implements code a B cost) (second : Implements next b C price)
    (h : Header s n) (pa : s.regs 16 = .inl p) (pb : s.regs 17 = .inl r)
    (src : s.regs 18 = .inl q) (tmp : s.regs 19 = .inl u) (dst : s.regs 20 = .inl v)
    (space : Space w n n p q u a) (dim : r+b.length < u) (sep : u+n ≤ v) (room : v+n < 2^w)
    (data : OutputsSlice s.mem p a) (other : OutputsSlice s.mem r b) (vec : Holds s q x) :
    ∃ t, ExecWithin w (.seq (invoke code 14 16 18 19) (invoke next 14 17 19 20)) s t
        (4+cost x+(4+price (B x))) ∧ Holds t v (C (B x)) ∧ Holds t u (B x) ∧
      Preserves s t ∧ Frame (M := real) Set.univ (Set.Ico u (u+n) ∪ Set.Ico v (v+n)) s t := by
  obtain ⟨d,run,_,out,save,rest⟩ := first.invoke_spec h h.rows pa src tmp
    (by decide) (by decide) (by decide) space data vec
  have hd := h.keep save
  obtain ⟨t,run',_,out',save',rest'⟩ := second.invoke_spec hd hd.rows
    ((save 17 (by decide)).trans pb) ((save 19 (by decide)).trans tmp) ((save 20 (by decide)).trans dst)
    (by decide) (by decide) (by decide) (show Space w n n r u v b from ⟨by omega,sep,room⟩)
    (keepSlice other (fun i hi => rest _ (by omega))) out
  refine ⟨_,run.seq run',out',fun i => (rest' _ (by omega)).trans (out i),
    save.trans save',⟨by simp,?_⟩⟩
  intro i hi
  simp at hi
  exact (rest' _ (by omega)).trans (rest _ (by omega))

def twice (op : Block) : Block :=
  .seq (invoke op 14 16 17 18) <| .seq (point 14 18 17) <|
    .seq (copy 5) (invoke op 14 16 17 18)

/-- Supply the first answer as the next request. The copy is part of
the program. A live vector in any other disjoint interval survives. -/
theorem twoQueries (op : Implements code a B cost) (h : Header s n)
    (pa : s.regs 16 = .inl p) (src : s.regs 17 = .inl q) (dst : s.regs 18 = .inl u)
    (space : Space w n n p q u a) (sep : p+a.length ≤ q)
    (data : OutputsSlice s.mem p a) (vec : Holds s q x) :
    ∃ t, ExecWithin w (twice code) s t (cost x + cost (B x) + 7*n+14) ∧
      Holds t u (B (B x)) ∧ Holds t q (B x) ∧ OutputsSlice t.mem p a ∧ Preserves s t ∧
      Frame (M := real) Set.univ (Set.Ico q (q+n) ∪ Set.Ico u (u+n)) s t := by
  have nFit := (Nat.le_add_left n u).trans_lt space.room
  have uFit := (Nat.le_add_right u n).trans_lt space.room
  have q_le_u := (Nat.le_add_right q n).trans space.vec
  obtain ⟨d,first,_,out,keep,frame⟩ := op.invoke_spec h h.rows pa src dst
    (by decide) (by decide) (by decide) space data vec
  have hd := h.keep keep
  obtain ⟨e,start,head,rs,rd,saved,mem⟩ := point_spec hd hd.rows
    ((keep 18 (by decide)).trans dst) ((keep 17 (by decide)).trans src)
    (by decide) (by decide) nFit uFit (q_le_u.trans_lt uFit)
  obtain ⟨f,moved,_,request,regs,rest⟩ := copy_spec (z := fun i => .inr (B x i))
    head rd rs (by decide) nFit (space.vec.trans uFit.le) space.room.le (.inr q_le_u)
    (fun i => (congrFun mem _).trans (out i)) (fun _ => rfl)
  have live := (keep.trans saved).trans (of_keep regs)
  have hf := h.keep live
  have unchanged {i : ℕ} (hq : i < q ∨ q+n ≤ i) (hu : i < u ∨ u+n ≤ i) :
      f.mem i = s.mem i := (rest i hq).trans ((congrFun mem i).trans (frame i hu))
  have beforeBuffer {b len base i : ℕ} (ends : b+len ≤ base) (hi : i < len) :
      b+i < base ∨ base+n ≤ b+i := .inl ((Nat.add_lt_add_left hi b).trans_le ends)
  have mat : OutputsSlice f.mem p a := keepSlice data fun _ hi =>
    unchanged (beforeBuffer sep hi) (beforeBuffer space.mat.le hi)
  obtain ⟨t,second,_,result,last,final⟩ := op.invoke_spec (x := B x) hf hf.rows
    ((live 16 (by decide)).trans pa) ((live 17 (by decide)).trans src) ((live 18 (by decide)).trans dst)
    (by decide) (by decide) (by decide) space mat request
  have run := first.seq (start.within.seq (moved.within.seq second))
  refine ⟨t,run.mono (by omega),result,
    fun i => (final _ (beforeBuffer space.vec i.isLt)).trans (request i),
    keepSlice mat (fun _ hi => final _ (beforeBuffer space.mat.le hi)),live.trans last,⟨by simp,?_⟩⟩
  intro i hi
  simp only [Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le, not_lt] at hi
  exact (final i hi.2).trans (unchanged hi.1 hi.2)

end Square
end
end MatrixAlgorithms.Operator
