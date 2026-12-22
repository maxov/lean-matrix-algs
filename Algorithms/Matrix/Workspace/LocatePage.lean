import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Workspace.Segment

/-! Recover a page address in a caller's registers after a virtual
machine returns. Only the segment base and stride must survive. -/
noncomputable section
namespace MatrixAlgorithms.Workspace.Segment
open Kernel RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w p a r : ℕ} {s : Data real r}

theorem page_bounds (p a : ℕ) (i : Page) :
    p ≤ page p a i ∧ page p a i+a < p+space a := by
  have bound := Nat.mul_le_mul_right a (show i.val+1 ≤ 32 from i.isLt)
  rw [Nat.succ_mul] at bound
  have := fit a
  unfold page base space
  omega

def locate (ptr stride dst tmp : Fin r) (i : Page) : Code real r :=
  .seq (.op (.const dst (.word i.val))) <| .seq (.op (.alu .wordMul dst ![dst,stride])) <|
  .seq (.op (.const tmp (.word 152))) <| .seq (.op (.alu .wordAdd dst ![dst,tmp]))
    (.op (.alu .wordAdd dst ![ptr,dst]))

theorem locate_spec {ptr stride dst tmp : Fin r} (i : Page)
    (addr : s.regs ptr = .inl p) (size : s.regs stride = .inl a)
    (free : [ptr,stride,dst,tmp].Nodup) (room : p+space a ≤ 2^w) :
    ∃ t, Exec w (locate ptr stride dst tmp i) s t 5 ∧
      t.regs dst = .inl (page p a i) ∧ Frame {dst,tmp} ∅ s t := by
  have bound := (page_bounds p a i).2.trans_le room
  have eq : page p a i = p+(i.val*a+152) := by unfold page base; omega
  rw [eq] at bound ⊢
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or] at free
  have run : ∃ t, Exec w (locate ptr stride dst tmp i) s t 5 ∧
      t.regs dst = .inl (p+(i.val*a+152)) := by
    unfold locate
    refine ⟨_,thenDo 4 (exec_word (n := i.val) (by omega)) <|
      thenDo 3 (exec_wordMul (i := i.val) (j := a) ?_ ?_ (by omega) (by omega) (by omega)) <|
      thenDo 2 (exec_word (n := 152) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := i.val*a) (v := 152) ?_ ?_ (by omega))
        (exec_wordAdd (u := p) (v := i.val*a+152) ?_ ?_ (by omega)),?_⟩
    all_goals simp [Data.set,free,size,addr]
  obtain ⟨t,go,out⟩ := run
  exact ⟨t,go,out,Frame.scratch go.within _ (by simp [locate,Frame.destination])⟩

end MatrixAlgorithms.Workspace.Segment
