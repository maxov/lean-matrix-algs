import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Indexed.GroupLabels

/-! Select the group keys and per-row capacities for just the requested
rows. The two output columns precede the direct-address scratch table. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Mark
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {n m w p q r a c z f : ℕ} {s : D}
    {rows : Fin m → Fin n} {labels : Fin n → Fin n} {cap : Vec n}
    {weights flags : Vec m} {K : ℝ}

def openGroups : Block :=
  .seq (.op (.alu .wordSub 4 ![15,2])) <| .seq (.op (.copy 5 19)) <|
  .seq (.op (.copy 6 20)) (.op (.copy 7 12))

def openCap : Block :=
  .seq (.op (.copy 4 15)) <| .seq (.op (.copy 7 19)) (.op (.copy 5 21))

def selectGroups : Block := .seq openGroups <| .seq groupLabels <| .seq openCap gather

theorem selectGroups_spec (head : Bounds s m) (sel : s.regs 19 = .inl q)
    (key : s.regs 20 = .inl r) (val : s.regs 21 = .inl c) (dst : s.regs 15 = .inl (p+m))
    (table : s.regs 12 = .inl a) (space : p+m+m ≤ a) (room : a+n < 2^w)
    (low : q+m ≤ p) (ks : r+n ≤ p ∨ a+n ≤ r) (vs : c+n ≤ p ∨ a+n ≤ c)
    (kf : r+n < 2^w) (vf : c+n < 2^w) (xs : Indices s q rows) (ys : Indices s r labels)
    (cs : Holds s c cap) :
    ∃ t, ExecWithin w selectGroups s t (29*m+16) ∧
      Indices t p (lastMatch (labels ∘ rows)) ∧ Holds t (p+m) (cap ∘ rows) ∧
      Kernel.Outside s t p (a+n-p) := by
  have sub := exec_wordSub (w := w) (dst := 4) dst head.len (by omega) (by omega)
  rw [Nat.add_sub_cancel] at sub
  have setup : ∃ d, Exec w openGroups s d 4 ∧ d.regs 4 = .inl p ∧ d.regs 5 = .inl q ∧
      d.regs 6 = .inl r ∧ d.regs 7 = .inl a ∧ d.mem = s.mem := by
    exact ⟨_,thenDo 3 sub <| thenDo 2 (exec_copy (n := q) (by exact sel) (by omega)) <|
      thenDo 1 (exec_copy (n := r) (by exact key) (by omega))
        (exec_copy (n := a) (by exact table) (by omega)),rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨d,prep,out,x,y,tbl,mem⟩ := setup
  have keep := Frame.saved prep.within
  obtain ⟨u,group,_,ids,k,fr⟩ := groupLabels_spec (rows := rows) (labels := labels)
    ⟨(keep 1 (by decide)).trans head.one,(keep 2 (by decide)).trans head.len⟩
    out x y tbl room (by omega) (.inl low) ks (by omega) kf
    (fun i => (congrFun mem _).trans (xs i)) (fun i => (congrFun mem _).trans (ys i))
  have init : ∃ v, Exec w openCap u v 3 ∧ v.regs 4 = .inl (p+m) ∧ v.regs 7 = .inl q ∧
      v.regs 5 = .inl c ∧ v.mem = u.mem := by
    have dptr := (k 15 (by decide)).trans ((keep 15 (by decide)).trans dst)
    have sptr := (k 19 (by decide)).trans ((keep 19 (by decide)).trans sel)
    have cptr := (k 21 (by decide)).trans ((keep 21 (by decide)).trans val)
    exact ⟨_,thenDo 2 (exec_copy dptr (by omega)) <|
      thenDo 1 (exec_copy (n := q) (by exact sptr) (by omega))
        (exec_copy (n := c) (by exact cptr) (by omega)),rfl,rfl,rfl,rfl⟩
  obtain ⟨v,start,dest,idx,src,same⟩ := init
  have both := prep.within.seq (group.seq start.within)
  have before (j) (hj : j < p ∨ a+n ≤ j) : v.mem j = s.mem j :=
    (congrFun same _).trans ((fr j hj).trans (congrFun mem _))
  obtain ⟨t,read,_,values,_,rest⟩ := gather_spec (index := rows) (x := cap)
    ⟨(Frame.saved both 1 (by rfl)).trans head.one,(Frame.saved both 2 (by rfl)).trans head.len⟩
    dest src idx (by omega : m < 2^w) (by omega) vf.le (by omega) (by omega) (by omega)
    (fun i => (before _ (by omega)).trans (cs i)) (fun i => (before _ (by omega)).trans (xs i))
  exact ⟨t,(prep.within.seq (group.seq (start.seq read).within)).mono (by omega),
    fun i => (rest _ (by omega)).trans ((congrFun same _).trans (ids i)),values,
    fun j hj => (rest j (by omega)).trans (before j (by omega))⟩

end MatrixAlgorithms.Indexed.Mark
