module
public import Algorithms.Machine.RAM.Clock
import all CslibFrontier.Computability.GenericRAM.Structured

/-! Checkpoints in flat RAM runs. Whenever execution gets past an
embedded structured block, its registers and memory at the boundary
are determined by the block's execution proof. -/
@[expose] public section
namespace RAMLib.Clock
open Cslib.GenericRAM
variable {M : Model} {r n j m B : ℕ} {k : M.Config} {p : Program M r}
    {s t u : State M r} {x y z : Data M r} {c d : Code M r}

def Checkpoint (k : M.Config) (p : Program M r) (s t : State M r) (n : ℕ) :=
  ∀ ⦃j u⦄, Runs k p s u (n+j) → Runs k p t u j

theorem Checkpoint.trans (a : Checkpoint k p s t n) (b : Checkpoint k p t u m) :
    Checkpoint k p s u (n+m) := by
  intro j v h
  rw [Nat.add_assoc] at h
  exact b (a h)

theorem split_prefix (h : Runs k p s t (n+m)) :
    ∃ u, Runs k p s u n ∧ Runs k p u t m := by
  induction m generalizing t with
  | zero => exact ⟨t,h,.refl _⟩
  | succ m ih =>
    obtain ⟨v,run,last⟩ := Relation.RelatesInSteps.succ_iff.mp h
    obtain ⟨u,left,right⟩ := ih run
    exact ⟨u,left,.tail _ _ _ _ right last⟩

theorem checkpoint_one (next : ∀ t', Next k p s t' → t' = t) : Checkpoint k p s t 1 := by
  intro j v h
  obtain ⟨u,first,rest⟩ := split_prefix (n := 1) h
  obtain ⟨_,eq,step⟩ := Relation.RelatesInSteps.succ_iff.mp first
  cases Relation.RelatesInSteps.zero_iff.mp eq
  rwa [← next u step]

private theorem continued {s t : State M r} (h : Outcome.continue k t = .next s) : s = t := by
  unfold Outcome.continue at h
  split at h
  · cases h; rfl
  contradiction

private def machine (k : M.Config) : Cslib.Program.FlatMachine (instructionSet (M := M) k r) where
  Instr := Instr M r
  op := .op
  goto := .jump
  jumpIf := .branch
  Step p s t := Checkpoint k p ⟨s.1,s.2⟩ ⟨t.1,t.2⟩ 1
  step_op := by
    intro p i o x y hp he
    apply checkpoint_one
    intro t h
    change o.eval k x = some y at he
    simp only [Next,step,hp,he] at h
    split at h
    · exact continued h
    contradiction
  step_goto := by
    intro p i l x hp
    apply checkpoint_one
    intro t h
    simp only [Next,step,hp] at h
    split at h
    · exact continued h
    contradiction
  step_jumpIf_pos := by
    intro p i l test x hp he
    apply checkpoint_one
    intro t h
    change test.eval k x = some true at he
    simp only [Next,step,hp,he,↓reduceIte] at h
    split at h
    · exact continued h
    contradiction
  step_jumpIf_neg := by
    intro p i l test x hp he
    apply checkpoint_one
    intro t h
    change test.eval k x = some false at he
    simp only [Next,step,hp,he,Bool.false_eq_true,↓reduceIte] at h
    split at h
    · exact continued h
    contradiction

private theorem assembly (c : Code M r) (i : ℕ) (k : M.Config) :
    Cslib.Program.Code.assemble (machine k) c i = c.assemble i := by
  induction c generalizing i <;> simp_all [Code.assemble,Cslib.Program.Code.assemble,machine]

theorem checkpoint (h : Exec k c x y n) (pre post : Program M r) :
    Checkpoint k (pre ++ c.assemble pre.length ++ post) ⟨pre.length,x⟩ ⟨pre.length+c.size,y⟩ n := by
  have run := Cslib.Program.Exec.runs (machine k) h pre post
  rw [assembly] at run
  suffices ∀ {p : Program M r} {a b : ℕ × Data M r} {n}, Relation.RelatesInSteps
      (fun i j => Checkpoint k p ⟨i.1,i.2⟩ ⟨j.1,j.2⟩ 1) a b n →
      Checkpoint k p ⟨a.1,a.2⟩ ⟨b.1,b.2⟩ n from by
    intro j u hu; exact this run hu
  intro p a b n e
  induction e with
  | refl => intro j u h; rwa [Nat.zero_add] at h
  | tail _ _ _ _ step ih => exact ih.trans step

end RAMLib.Clock

namespace RAMLib.Clock
open Cslib.GenericRAM
variable {M : Model} {r n j m B : ℕ} {k : M.Config} {p : Program M r}
    {s t u : State M r} {x y z : Data M r} {c d : Code M r}

theorem loop_checkpoint {b : Cond M r} (test : b.eval k x = some true)
    (body : Exec k c x y n) (pre post : Program M r) :
    let i := pre.length
    let loop : Code M r := .loop b c
    Checkpoint k (pre ++ loop.assemble i ++ post) ⟨i,x⟩ ⟨i,y⟩ (n+2) := by
  let i := pre.length
  let front := pre ++ [Instr.branch b (i+2),Instr.jump (i+c.size+3)]
  let mid := c.assemble (i+2)
  let rest := Instr.jump (M := M) (r := r) i :: post
  let p := front ++ mid ++ rest
  have len : front.length = i+2 := by simp [front,i]
  have a : Checkpoint k p ⟨i,x⟩ ⟨i+2,x⟩ 1 := by
    have hp : p[i]? = some (.branch b (i+2)) := by
      simp only [p,front,List.append_assoc]
      rw [List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    intro j u run; exact (machine (M := M) (r := r) k).step_jumpIf_pos hp test run
  have work : Checkpoint k p ⟨i+2,x⟩ ⟨i+2+c.size,y⟩ n := by
    have h := checkpoint body front rest
    rw [len] at h
    exact h
  have z : Checkpoint k p ⟨i+2+c.size,y⟩ ⟨i,y⟩ 1 := by
    have off : (front ++ mid).length = i+2+c.size := by simp [len,mid]
    have hp : p[i+2+c.size]? = some (.jump i) := by
      unfold p
      rw [List.getElem?_append_right off.le,off,Nat.sub_self]
      rfl
    intro j u run; exact (machine (M := M) (r := r) k).step_goto hp run
  have eq : pre ++ Code.assemble (.loop b c) i ++ post = p := by
    simp [Code.assemble,Cslib.Program.Code.assemble,p,front,mid,rest]
  dsimp only
  rw [eq,show n+2 = 1+n+1 by omega]
  intro j u h
  exact Checkpoint.trans (Checkpoint.trans a work) z h

end RAMLib.Clock
