import Algorithms.Matrix.Indexed.SelectGroups
import Algorithms.Matrix.Indexed.MarkEquiv

/-! One group test on a selection of a larger table. Accumulation uses
one slot per selected row, so no global table needs to be cleared. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Mark
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {n m w p q r a c z f : ℕ} {s : D}
    {rows : Fin m → Fin n} {labels : Fin n → Fin n} {cap : Vec n}
    {weights flags : Vec m} {K : ℝ}

def openTotals : Block :=
  .seq (.op (.alu .wordSub 7 ![15,2])) <| .seq (.op (.copy 4 12)) <|
  .seq (.op (.copy 6 22)) <| .seq (.op (.copy 13 12)) (.op (.copy 14 2))

def testSelected : Block := .seq selectGroups <| .seq openTotals accumulate

theorem testSelected_spec (head : Bounds s m) (sel : s.regs 19 = .inl q)
    (key : s.regs 20 = .inl r) (val : s.regs 21 = .inl c) (dst : s.regs 15 = .inl (p+m))
    (table : s.regs 12 = .inl a) (wt : s.regs 22 = .inl z) (ret : s.regs 18 = .inl f)
    (scale : s.regs 16 = .inr K) (unit : s.regs 17 = .inr 1)
    (small : m ≤ n) (space : p+m+m ≤ a) (room : a+n < 2^w)
    (low : q+m ≤ p) (ks : r+n ≤ p ∨ a+n ≤ r) (vs : c+n ≤ p ∨ a+n ≤ c)
    (kf : r+n < 2^w) (vf : c+n < 2^w) (lo : z+m ≤ p) (hi : f+1+m ≤ p)
    (xs : Indices s q rows) (ys : Indices s r labels) (cs : Holds s c cap)
    (mass : Holds s z weights) (prev : Holds s (f+1) flags) :
    ∃ t, ExecWithin w testSelected s t (60*m+32) ∧
      Holds t (f+1) (Level.apply weights K flags (grouped (labels ∘ rows) (cap ∘ rows))) ∧
      (∀ j, j < f+1 ∨ f+1+m ≤ j → j < p ∨ a+n ≤ j → t.mem j = s.mem j) := by
  obtain ⟨d,select,ids,caps,rest⟩ :=
    selectGroups_spec head sel key val dst table space room low ks vs kf vf xs ys cs
  have k := Frame.saved select
  have len := (k 2 (by decide)).trans head.len
  have ptr := (k 12 (by decide)).trans table
  have old := (k 15 (by decide)).trans dst
  have src := (k 22 (by decide)).trans wt
  have sub := exec_wordSub (w := w) (dst := 7) old len (by omega) (by omega)
  rw [Nat.add_sub_cancel] at sub
  have setup : ∃ u, Exec w openTotals d u 5 ∧ u.regs 7 = .inl p ∧ u.regs 4 = .inl a ∧
      u.regs 6 = .inl z ∧ u.regs 13 = .inl a ∧ u.regs 14 = .inl m ∧ u.mem = d.mem := by
    exact ⟨_,thenDo 4 sub <| thenDo 3 (exec_copy (n := a) (by exact ptr) (by omega)) <|
      thenDo 2 (exec_copy (n := z) (by exact src) (by omega)) <|
      thenDo 1 (exec_copy (n := a) (by exact ptr) (by omega))
        (exec_copy (n := m) (by exact len) (by omega)),rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,prep,keys,out,wts,cur,size,mem⟩ := setup
  have keep := Frame.saved (select.seq prep.within)
  have same (j) (hj : j < p ∨ a+n ≤ j) : u.mem j = s.mem j :=
    (congrFun mem j).trans (rest j (by omega))
  obtain ⟨t,pass,values,fr⟩ := accumulate_spec (flags := flags) (weights := weights)
    (index := lastMatch (labels ∘ rows)) (cap := cap ∘ rows)
    ⟨(keep 1 (by rfl)).trans head.one,(keep 2 (by rfl)).trans head.len⟩
    ((keep 18 (by rfl)).trans ret) wts keys ((keep 15 (by rfl)).trans dst)
    ((keep 12 (by rfl)).trans table) out cur size
    ((keep 16 (by rfl)).trans scale) ((keep 17 (by rfl)).trans unit)
    hi le_rfl space (by omega) (by omega : a+m < 2^w)
    (fun i => (same _ (by omega)).trans (prev i))
    (fun i => (congrFun mem _).trans (ids i))
    (fun i => (same _ (by omega)).trans (mass i))
    (fun i => (congrFun mem _).trans (caps i))
  exact ⟨t,(select.seq (prep.seq pass).within).mono (by omega),values,
    fun j hj hj' => (fr j hj (by omega)).trans (same j hj')⟩

end MatrixAlgorithms.Indexed.Mark
