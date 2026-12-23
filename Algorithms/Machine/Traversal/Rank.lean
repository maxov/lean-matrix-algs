module
public import Algorithms.Foundations.Sequence.Rank
public import Algorithms.Machine.Algebraic.Tabulate
public import Algorithms.Machine.Algebraic.Order
public import Algorithms.Machine.Memory.Scratch

/-! Replace an array of field values by the dense ranks of those
strictly between two bounds. Rejected keys get the array length.
Register 13 returns the number of accepted keys. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Rank
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {n w p k : ℕ} {s : Data real 24} {x lo hi : ℝ}

def select : Code real 24 :=
  .branch (.test .lt ![11,8])
    (.branch (.test .lt ![8,12])
      (.seq (.op (.copy 8 13)) (.op (.alu .wordAdd 13 ![13,1]))) (.op (.copy 8 2)))
    (.op (.copy 8 2))

theorem select_spec (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl n)
    (val : s.regs 8 = .inr x) (low : s.regs 11 = .inr lo) (high : s.regs 12 = .inr hi)
    (count : s.regs 13 = .inl k) (fit : n < 2^w) (room : k+1 < 2^w) :
    ∃ t, ExecWithin w select s t 4 ∧
      t.regs 8 = .inl (if lo < x ∧ x < hi then k else n) ∧
      t.regs 13 = .inl (k + if lo < x ∧ x < hi then 1 else 0) := by
  have a := lt_eval w low val
  have b := lt_eval w val high
  by_cases u : lo < x
  · by_cases v : x < hi
    · have save := exec_copy (dst := 8) count (by omega : k < 2^w)
      have inc := exec_wordAdd (x := s.set 8 (.inl k)) (a := 13) (b := 1) (dst := 13)
        count one room
      simp only [u,v,and_self,↓reduceIte]
      exact ⟨_,⟨4,le_rfl,.branch_pos (n := 3) (a.trans (by simp [u]))
        (.branch_pos (n := 2) (b.trans (by simp [v])) (save.seq inc))⟩,rfl,rfl⟩
    simp only [v,and_false,↓reduceIte,Nat.add_zero]
    exact ⟨_,⟨4,le_rfl,.branch_pos (n := 3) (a.trans (by simp [u]))
      (.branch_neg (n := 1) (b.trans (by simp [v])) (exec_copy len fit))⟩,rfl,count⟩
  simp only [u,false_and,↓reduceIte,Nat.add_zero]
  exact ⟨_,⟨3,by decide,.branch_neg (n := 1) (a.trans (by simp [u])) (exec_copy len fit)⟩,rfl,count⟩

def visit : Code real 24 :=
  .seq (loadAt 8 9 4 3) <| .seq select <| .seq (storeAt 8 9 4 3)
    (.op (.alu .wordAdd 3 ![3,1]))

def program : Code real 24 :=
  .seq (.op (.const 13 (.word 0))) <| .seq (.op (.const 3 (.word 0)))
    (.loop (belowLength 3 2) visit)

variable {α : Type*} [Fintype α] (e : α ≃ Fin n) (P : α → Prop) [DecidablePred P]

def entry (i : Fin n) := if P (e.symm i) then rankBefore e P i.val else n

theorem program_spec {a : Fin n → ℝ} (test : ∀ i, P (e.symm i) ↔ lo < a i ∧ a i < hi)
    (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl n) (base : s.regs 4 = .inl p)
    (low : s.regs 11 = .inr lo) (high : s.regs 12 = .inr hi)
    (data : ∀ i : Fin n, s.mem (p+i.val) = .inr (a i)) (room : p+n < 2^w) (wide : n+1 < 2^w) :
    ∃ t, ExecWithin w program s t (1+(1+(n*11+2))) ∧
      t.regs 13 = .inl (Fintype.card (Subtype P)) ∧
      (∀ i : Fin n, t.mem (p+i.val) = .inl (entry e P i)) ∧
      Frame (M := real) {3,8,9,13} (Set.Ico p (p+n)) s t := by
  have fit : n < 2^w := by omega
  have bound : Fintype.card (Subtype P) ≤ n :=
    (Fintype.card_subtype_le _).trans_eq ((Fintype.card_congr e).trans (Fintype.card_fin n))
  let I (k : ℕ) (d : Data real 24) := d.regs 3 = .inl k ∧ d.regs 13 = .inl (rankBefore e P k) ∧
    (∀ i : Fin n, i.val < k → d.mem (p+i.val) = .inl (entry e P i)) ∧
    Frame (M := real) {3,8,9,13} (Set.Ico p (p+k)) s d
  let z := (s.set 13 (.inl 0)).set 3 (.inl 0)
  have start : I 0 z := by
    refine ⟨rfl,by rw [rankBefore.zero]; rfl,fun _ h => (Nat.not_lt_zero _ h).elim,?_,?_⟩
    · intro j hj
      simp at hj
      simp [z,Data.set,hj]
    exact fun _ _ => rfl
  have step (k d) (h : I k d) (lt : k < n) : ∃ t, ExecWithin w visit d t 9 ∧ I (k+1) t := by
    obtain ⟨cur,count,prev,fr⟩ := h
    let i : Fin n := ⟨k,lt⟩
    have small := (rankBefore.mono e P lt.le).trans ((rankBefore.finish e P).le.trans bound)
    have addr := (fr.reg 4 (by decide)).trans base
    have cell := (fr.mem (p+k) (by simp)).trans (data i)
    have load := exec_loadFieldAt (dst := 8) (tmp := 9) addr cur (by omega : p+k < 2^w) cell
    let b := (d.set 9 (.inl (p+k))).set 8 (.inr (a i))
    obtain ⟨u,run,val,next⟩ := select_spec (s := b) ((fr.reg 1 (by decide)).trans one)
      ((fr.reg 2 (by decide)).trans len) (x := a i) rfl ((fr.reg 11 (by decide)).trans low)
      ((fr.reg 12 (by decide)).trans high) count fit (by omega)
    simp only [← test i] at val next
    rw [← show i.val = k from rfl,← rankBefore.step] at next
    have pre : ExecWithin w (.seq (loadAt 8 9 4 3) select) d u 6 := load.within.seq run
    have keep := Frame.scratch pre {8,9,13} (by decide)
    have ok : entry e P i < 2^w := by unfold entry; split; exact small.trans_lt fit; exact fit
    have put := exec_storeWordAt (tmp := 9) ((keep.reg 4 (by decide)).trans addr)
      ((keep.reg 3 (by decide)).trans cur) (by omega : p+k < 2^w) (by decide) val ok
    let v := (u.set 9 (.inl (p+k))).write (p+k) (.inl (entry e P i))
    have inc := exec_wordAdd (x := v) (dst := 3) (a := 3) (b := 1)
      ((keep.reg 3 (by decide)).trans cur) ((keep.reg 1 (by decide)).trans
        ((fr.reg 1 (by decide)).trans one)) (by omega : k+1 < 2^w)
    have same (j) (ne : j ≠ p+k) : v.mem j = d.mem j :=
      (Function.update_of_ne ne _ _).trans (congrFun keep.mem_eq j)
    refine ⟨_,load.within.seq (run.seq (put.within.seq inc.within)),rfl,next,?_,?_,?_⟩
    · intro j hj
      by_cases eq : j = i
      · subst j; exact Function.update_self ..
      have ne : j.val ≠ k := fun h => eq (Fin.ext h)
      exact (same _ (by omega)).trans (prev j (by omega))
    · intro j hj
      have old := (keep.reg j (by simp at hj ⊢; tauto)).trans (fr.reg j hj)
      simp at hj
      simpa [v,Data.set,Data.write,hj] using old
    intro j hj
    simp at hj
    exact (same _ (by omega)).trans (fr.mem j (by simp; omega))
  obtain ⟨t,run,_,num,out,fr⟩ := scan 3 2 fit I
    (fun _ _ h => ⟨h.1,(h.2.2.2.reg 2 (by decide)).trans len⟩) start step
  rw [rankBefore.finish] at num
  exact ⟨t,(exec_word (s := s) (dst := 13) (Nat.two_pow_pos w)).within.seq
    ((exec_word (dst := 3) (Nat.two_pow_pos w)).within.seq run),num,fun i => out i i.isLt,fr⟩

end RAMLib.Algebraic.Rank
