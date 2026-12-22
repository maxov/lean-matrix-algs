module
public import Algorithms.Machine.Memory.Peak

/-! Certify a variable-length loop by counting its actual iterations.
The storage proof uses the remaining trace as the checkpoint invariant. -/
@[expose] public section
namespace RAMLib.Clock
open Cslib.GenericRAM
variable {M : Model} {r n B j m : ℕ} {k : M.Config} {b : Cond M r}
    {x y z : Data M r} {c d : Code M r} {W : Finset M.Address}

inductive Iterations (k : M.Config) (b : Cond M r) (c : Code M r) (W : Finset M.Address)
    (B : ℕ) : Data M r → Data M r → ℕ → Prop
  | stop {x : Data M r} : b.eval k x = some false → Iterations k b c W B x x 0
  | step {x y z : Data M r} {n : ℕ} : b.eval k x = some true → ExecWithin k c x y B →
      Frame Set.univ (↑W) x y → Iterations k b c W B y z n → Iterations k b c W B x z (n+1)

theorem Iterations.run (trace : Iterations k b c W B x y n) :
    ExecWithin k (.loop b c) x y ((B+2)*n+2) := by
  induction trace with
  | stop no => exact .loop_exit no
  | step yes body _ _ ih =>
    exact (Cslib.Program.ExecWithin.loop_iter yes body ih).mono (by rw [Nat.mul_succ]; omega)

/-- Combine a total budget with a bound on changed memory at every
prefix of a block embedded in an arbitrary flat program. -/
def Checked (k : M.Config) (c : Code M r) (x y : Data M r) (n B : ℕ) :=
  ∃ j ≤ n, Exec k c x y j ∧ Local k c x j B

theorem Checked.within (e : Checked k c x y n B) : ExecWithin k c x y n := by
  obtain ⟨_,le,run,_⟩ := e
  exact ⟨_,le,run⟩

theorem Checked.mono (e : Checked k c x y n B) (time : n ≤ m) (space : B ≤ j) :
    Checked k c x y m j := by
  obtain ⟨i,hi,run,safe⟩ := e
  refine ⟨i,hi.trans time,run,?_⟩
  intro left right a ha t h
  obtain ⟨U,card,fr⟩ := safe left right a ha t h
  exact ⟨U,card.trans space,fr⟩

theorem Checked.seq {A : ℕ} (h : Checked k c x y n A) (tail : Checked k d y z m B) :
    Checked k (.seq c d) x z (n+m) (A+B) := by
  obtain ⟨i,hi,pre,first⟩ := h
  obtain ⟨j,hj,run,last⟩ := tail
  exact ⟨_,Nat.add_le_add hi hj,pre.seq run,first.combine pre last⟩

theorem Checked.prepend (e : ExecWithin k c x y n) (tail : Checked k d y z m B) :
    Checked k (.seq c d) x z (n+m) (n+B) := by
  obtain ⟨i,hi,pre⟩ := e
  obtain ⟨j,hj,run,space⟩ := tail
  refine ⟨_,Nat.add_le_add hi hj,pre.seq run,?_⟩
  intro left right a ha t h
  obtain ⟨U,card,fr⟩ := Local.seq pre space left right a ha t h
  exact ⟨U,by omega,fr⟩

theorem Checked.append (e : Checked k c x y n B) (tail : Exec k d y z m) :
    Checked k (.seq c d) x z (n+m) (B+m) := by
  obtain ⟨i,hi,run,space⟩ := e
  exact ⟨_,Nat.add_le_add_right hi _,run.seq tail,space.append d m⟩

theorem Checked.appendWithin (e : Checked k c x y n B) (tail : ExecWithin k d y z m) :
    Checked k (.seq c d) x z (n+m) (B+m) := by
  obtain ⟨j,hj,run⟩ := tail
  exact (e.append run).mono (Nat.add_le_add_left hj _) (Nat.add_le_add_left hj _)

theorem Iterations.check (trace : Iterations k b c W B x y n) :
    Checked k (.loop b c) x y ((B+2)*n+2) (W.card+(B+2)) := by
  let I (i : ℕ) (t : Data M r) := Iterations k b c W B t y (n-i)
  have done (t) (h : I n t) : b.eval k t = some false := by
    unfold I at h
    rw [Nat.sub_self] at h
    cases h with | stop no => exact no
  have step (i) (lt : i < n) (t) (h : I i t) : b.eval k t = some true ∧
      ∃ u j, j ≤ B ∧ Exec k c t u j ∧ I (i+1) u ∧ Frame Set.univ (↑W) t u := by
    unfold I at h
    rw [show n-i = n-(i+1)+1 by omega] at h
    cases h with
    | step yes body fr rest =>
      obtain ⟨j,le,run⟩ := body
      exact ⟨yes,_,j,le,run,rest,fr⟩
  obtain ⟨t,j,e,_,space⟩ := loop W I trace done step
  obtain ⟨i,le,run⟩ := trace.run
  obtain ⟨rfl,rfl⟩ := Cslib.Program.Exec.unique e run
  exact ⟨j,le,e,space⟩

theorem Checked.finish (e : Checked k c x y n B) (out : Fin r)
    (pc : ∀ i ≤ c.size, M.validPC k i = true) (fit : M.validMove k (y.regs out) = true) :
    (∃ j ≤ n, Runs k (c.program out) ⟨0,x⟩ ⟨c.size,y⟩ j ∧
      Executes k (c.program out) ⟨0,x⟩ (y.regs out) (j+1)) ∧
    ∀ fuel, Space k (c.program out) fuel ⟨0,x⟩ B := by
  obtain ⟨j,le,run,space⟩ := e
  exact ⟨⟨j,le,Exec.runs_program run out pc,Exec.executes run out pc fit⟩,
    space.finish run out pc fit⟩

end RAMLib.Clock
