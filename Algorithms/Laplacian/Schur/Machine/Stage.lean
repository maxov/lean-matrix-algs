import Computation.Memory.Scratch
import Algorithms.Laplacian.Schur.Machine.Write

namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w p q r c v : ℕ} {s t : D} {A : Mat n} {k i : Fin n} {l : List (Edit n)}

structure Live (p : ℕ) (a : GraphAlgorithms.Schur.State n) (s : D) : Prop where
  ptr : Slots n p s
  mat : Holds s p (Dense.flat a.mat)
  table : Table p a.ops s

def readPivot : Block :=
  .seq (.op (.alu .wordMul 22 ![14,17])) <| .seq (.op (.alu .wordAdd 22 ![17,22]))
    (loadAt 21 10 6 22)

def stage : Block := .seq readPivot <| .seq recordAll <| .seq replace (.op (.alu .wordAdd 17 ![17,1]))

abbrev stageTime (n : ℕ) := 4+((1+(n*23+2))+((24*(n*n)+10)+1))

variable {a : GraphAlgorithms.Schur.State n}

theorem stage_spec (net : Network a.mat) (h : Live p a s) (idx : s.regs 17 = .inl k.val)
    (cap : a.ops.length+n ≤ n*n) (room : limit p n < 2^w) :
    ∃ t, ExecWithin w stage s t (stageTime n) ∧ Live p (advance a k) t ∧
      t.regs 17 = .inl (k.val+1) ∧ (∀ j, j < p ∨ limit p n ≤ j → t.mem j = s.mem j) := by
  have fit : finish p n < 2^w := by unfold limit vals cols rows at room; omega
  have low : column p n = p+n*n+n*n := rfl
  have endCol : finish p n = column p n+n := rfl
  have off := Dense.offset_lt k k
  let d := (((s.set 22 (.inl (n*k.val))).set 22 (.inl (k.val+n*k.val))).set 10
    (.inl (p+(k.val+n*k.val)))).set 21 (.inr (a.mat k k))
  have read : Exec w readPivot s d 4 := by
    unfold readPivot
    exact thenDo 3 (exec_wordMul h.ptr.dim idx (by omega) (by omega) (by omega)) <|
      thenDo 2 (exec_wordAdd (u := k.val) (v := n*k.val) (by exact idx) rfl (by omega))
        (exec_loadFieldAt (a := p) (i := k.val+n*k.val) (by exact h.ptr.src) rfl (by omega)
          (Dense.cell h.mat k k))
  have ptr : Slots n p d := by
    apply h.ptr.keep
    intro j hj _ _ _ a b
    have ne := (protected_ne hj).2.2.2.1
    simp [d,Data.set,a,b,ne]
  obtain ⟨e,recorded,table,save,col,mem⟩ := recordAll_spec net ptr (k := k) idx rfl
    h.mat (h.table.keep rfl (fun _ _ => rfl)) cap room
  have ptr' : Slots n p e := ptr.keep fun j hj _ _ ne _ _ => save j hj ne
  obtain ⟨u,pass,mat,saved,frame⟩ := replace_spec net ptr'.toRow
    ((save 17 (by decide) (by decide)).trans idx)
    ((save 21 (by decide) (by decide)).trans (show d.regs 21 = .inr (a.mat k k) from rfl))
    ((save 22 (by decide) (by decide)).trans rfl)
    (fun j => (mem _ (by omega)).trans (h.mat j)) col fit
  have inc := exec_wordAdd (dst := 17)
    ((saved 17 (by decide) (by decide)).trans ((save 17 (by decide) (by decide)).trans idx))
    ((saved 1 (by decide) (by decide)).trans ptr'.one) (by omega : k.val+1 < 2^w)
  refine ⟨_,read.within.seq (recorded.seq (pass.within.seq inc.within)),⟨?_,mat,?_⟩,rfl,?_⟩
  · exact ptr'.keep fun j hj ne n17 _ _ _ =>
      (Function.update_of_ne n17 _ _).trans (saved j hj ne)
  · exact table.keep (saved 16 (by decide) (by decide)) fun j hj =>
      frame j (by unfold rows at hj; omega)
  · intro j hj
    have high : column p n ≤ limit p n := by unfold limit vals cols rows; omega
    exact (frame j (by omega)).trans (mem j (by omega))

def stages : Block := .loop (belowLength 17 14) stage

def time (n : ℕ) := n*(stageTime n+2)+2

/-- Begin at any index. The skipped vertices remain in the live Schur
complement, while the table stores precisely the edits of this suffix. -/
theorem stages_from {lo : ℕ} (start : lo ≤ n) (net : Network A) (h : Live p (build A []) s)
    (idx : s.regs 17 = .inl lo) (room : limit p n < 2^w) :
    ∃ t, ExecWithin w stages s t ((n-lo)*(stageTime n+2)+2) ∧
      Live p (build A ((order n).drop lo)) t ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧
      (∀ j, j < p ∨ limit p n ≤ j → t.mem j = s.mem j) := by
  let I := fun i d => Live p (build A (((order n).take i).drop lo)) d ∧ d.regs 17 = .inl i ∧ lo ≤ i ∧
    (∀ j, j < p ∨ limit p n ≤ j → d.mem j = s.mem j)
  have init : I lo s := by
    refine ⟨?_,idx,le_rfl,fun _ _ => rfl⟩
    simpa using h
  have step (i : ℕ) (d : D) (hd : I i d) (hi : i < n) :
      ∃ t, ExecWithin w stage d t (stageTime n) ∧ I (i+1) t := by
    have hl : i < (order n).length := by simpa [order] using hi
    have bound := length_bound A (((order n).take i).drop lo)
    rw [List.length_drop,List.length_take,min_eq_left hl.le] at bound
    have cap := bound.trans (Nat.mul_le_mul_right n (Nat.sub_le i lo))
    have le := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at le
    obtain ⟨t,run,live,next,mem⟩ := stage_spec (k := ⟨i,hi⟩) (build_network net _) hd.1 hd.2.1
      (by omega) room
    refine ⟨_,run,?_,next,hd.2.2.1.trans (Nat.le_succ _),
      fun j hj => (mem j hj).trans (hd.2.2.2 j hj)⟩
    have enough : lo ≤ ((order n).take i).length := by
      rw [List.length_take,min_eq_left hl.le]
      exact hd.2.2.1
    rw [List.take_succ_eq_append_getElem hl,List.drop_append_of_le_length enough,build_append]
    simpa [order] using live
  obtain ⟨t,run,done⟩ := scanFrom (body := stage) (b := stageTime n) 17 14
    (by unfold limit at room; omega : n < 2^w) start I (fun _ _ g => ⟨g.2.1,g.1.ptr.dim⟩) init step
  refine ⟨t,run,?_,?_,?_,done.2.2.2⟩
  · simpa only [order,List.take_of_length_le (List.length_finRange (n := n)).le] using done.1
  all_goals exact Frame.saved run _ (by decide)

theorem stages_spec (net : Network A) (h : Live p (build A []) s)
    (idx : s.regs 17 = .inl 0) (room : limit p n < 2^w) :
    ∃ t, ExecWithin w stages s t (time n) ∧ Live p (raw A) t ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧
      (∀ j, j < p ∨ limit p n ≤ j → t.mem j = s.mem j) := by
  simpa only [Nat.sub_zero,List.drop_zero,time,raw] using
    stages_from (Nat.zero_le n) net h idx room

end
end GraphAlgorithms.Schur.Machine
