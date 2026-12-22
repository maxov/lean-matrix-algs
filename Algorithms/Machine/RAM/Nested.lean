module
public import Algorithms.Machine.RAM.Iterations
import all CslibFrontier.Computability.GenericRAM.Structured

/-! Compose space-checked loops. A time potential can depend on the
current state. Only the persistent footprint and one body's peak
matter for space, even when the body is itself a long-running loop. -/
public section
namespace RAMLib.Clock
open Cslib.GenericRAM
variable {M : Model} {r n j m B : ℕ} {k : M.Config} {b : Cond M r}
    {x y z : Data M r} {c : Code M r}

/-- The same entry instruction precedes a loop body and either arm of
a conditional. The branch itself changes no memory. -/
theorem Local.enter {p : Program M r} {i l : ℕ} {flag : Bool}
    (h : Local k c x n B) (front rest : Program M r)
    (layout : p = front ++ c.assemble front.length ++ rest)
    (jump : p[i]? = some (.branch b l)) (test : b.eval k x = some flag)
    (target : front.length = if flag then l else i+1) :
    Space k p (n+1) ⟨i,x⟩ (B+1) := by
  have enter : Checkpoint k p ⟨i,x⟩ ⟨front.length,x⟩ 1 := by
    apply checkpoint_one
    intro u step'
    rw [target]
    cases flag <;> simp only [Next,step,jump,test,Bool.false_eq_true,↓reduceIte] at step' ⊢ <;>
      split at step'
    all_goals try contradiction
    all_goals
      unfold Outcome.continue at step'
      split at step'
      · cases step'; rfl
      contradiction
  intro a le t run
  by_cases empty : a = 0
  · obtain ⟨W,bd,fr⟩ := prefix_space run
    exact ⟨W,by omega,fr⟩
  rw [show a = 1+(a-1) by omega] at run
  have next := enter run
  rw [layout] at next
  obtain ⟨W,bd,fr⟩ := h front rest (a-1) (by omega) _ next
  exact ⟨W,by omega,fr⟩

/-- A prefix of one iteration, including the branch and the back edge. -/
theorem Local.iteration (h : Local k c x n B) (test : b.eval k x = some true) :
    Local k (.loop b c) x (n+2) (B+2) := by
  intro pre post
  let i := pre.length
  let front := pre ++ [Instr.branch b (i+2),Instr.jump (i+c.size+3)]
  let rest := Instr.jump (M := M) (r := r) i :: post
  apply (h.extra 1).enter (l := i+2) front rest _ _ test
  · simp [front,i]
  · rw [show front.length = i+2 by simp [front,i]]
    simp [Code.assemble,Cslib.Program.Code.assemble,front,rest,i]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem Checked.branch_pos {d : Code M r} (test : b.eval k x = some true)
    (run : Checked k c x y n B) : Checked k (.branch b c d) x y (n+1) (B+1) := by
  obtain ⟨j,le,exec,h⟩ := run
  refine ⟨j+1,by omega,.branch_pos test exec,?_⟩
  intro pre post
  let i := pre.length
  let front := pre ++ [Instr.branch b (i+d.size+2)] ++ d.assemble (i+1) ++
    [Instr.jump (i+d.size+c.size+2)]
  apply h.enter (l := i+d.size+2) front post _ _ test
  · simp [front,i]; omega
  · rw [show front.length = i+d.size+2 by simp [front,i]; omega]
    simp [Code.assemble,Cslib.Program.Code.assemble,front,i]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem Checked.branch_neg {d : Code M r} (test : b.eval k x = some false)
    (run : Checked k d x y n B) : Checked k (.branch b c d) x y (n+2) (B+2) := by
  obtain ⟨j,le,exec,h⟩ := run
  refine ⟨j+2,by omega,.branch_neg test exec,?_⟩
  intro pre post
  let i := pre.length
  let front := pre ++ [Instr.branch b (i+d.size+2)]
  let rest := Instr.jump (i+d.size+c.size+2) :: (c.assemble (i+d.size+2) ++ post)
  apply (h.extra 1).enter (l := i+d.size+2) front rest _ _ test
  · simp [front,i]
  · simp [Code.assemble,Cslib.Program.Code.assemble,front,rest,i]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem Checked.loop {α : Type*} {a : α} (W : Finset M.Address)
    (I : α → Data M r → Prop) (potential : α → ℕ)
    (start : I a x)
    (guard : ∀ u d, I u d → ∃ flag, b.eval k d = some flag)
    (step : ∀ u d, I u d → b.eval k d = some true →
      ∃ v e j, Checked k c d e j B ∧ I v e ∧ Frame Set.univ (↑W) d e ∧
        j+2+potential v ≤ potential u) :
    ∃ u t, Checked k (.loop b c) x t (potential a+2) (W.card+(B+2)) ∧
      I u t ∧ b.eval k t = some false := by
  let Safe (z : Data M r) :=
    ∃ U : Finset M.Address, U.card ≤ W.card+(B+2) ∧ Frame Set.univ (↑U) x z
  let code : Code M r := .loop b c
  suffices ∀ fuel u d, I u d → potential u ≤ fuel → Frame Set.univ (↑W) x d →
      ∃ v t n, n ≤ potential u+2 ∧ Exec k code d t n ∧ I v t ∧ b.eval k t = some false ∧
        ∀ (pre post : Program M r) l, l ≤ n → ∀ z,
          Runs k (pre ++ code.assemble pre.length ++ post) ⟨pre.length,d⟩ z l → Safe z.data by
    obtain ⟨v,t,n,le,run,out,no,mem⟩ := this _ a x start le_rfl (.refl x)
    exact ⟨v,t,⟨n,le,run,mem⟩,out,no⟩
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro u d inv le f
    obtain ⟨flag,test⟩ := guard _ _ inv
    cases flag with
    | false =>
      exact ⟨u,d,2,by omega,.loop_exit test,inv,test,fun _ _ _ hl _ run => along f run (by omega)⟩
    | true =>
      obtain ⟨v,e,j,⟨m,tm,body,localSpace⟩,next,fr,pay⟩ := step u d inv test
      obtain ⟨w,t,n,tn,tail,last,no,safe⟩ :=
        ih (potential v) (by omega) v e next le_rfl (f.trans fr)
      refine ⟨w,t,m+n+2,by omega,.loop_iter test body tail,last,no,?_⟩
      intro pre post l hl z run
      by_cases small : l ≤ m+2
      · obtain ⟨U,bd,g⟩ := localSpace.iteration test pre post l small z run
        exact ⟨W ∪ U,(Finset.card_union_le ..).trans (by omega),by simpa using f.union g⟩
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
      exact safe pre post q (by omega) z (loop_checkpoint test body pre post run)

/-- A fixed budget per iteration also works for a cursor that can skip
records or jump straight to the end. -/
theorem Checked.advancing (W : Finset M.Address) (I : ℕ → Data M r → Prop)
    (guard : ∀ i d, I i d → b.eval k d = some (decide (i < n)))
    (start : I 0 x)
    (step : ∀ i d, I i d → i < n →
      ∃ t j, Checked k c d t m B ∧ i < j ∧ j ≤ n ∧ I j t ∧ Frame Set.univ (↑W) d t) :
    ∃ t, Checked k (.loop b c) x t (n*(m+2)+2) (W.card+(B+2)) ∧ I n t := by
  obtain ⟨i,t,run,⟨inv,le⟩,stop⟩ := Checked.loop (c := c) (B := B) W
    (fun i d => I i d ∧ i ≤ n) (fun i => (n-i)*(m+2))
    (show I 0 x ∧ 0 ≤ n from ⟨start,Nat.zero_le _⟩)
    (fun _ _ h => ⟨_,guard _ _ h.1⟩) (by
      intro i d h test
      have lt : i < n := by simpa [guard i d h.1] using test
      obtain ⟨e,j,exec,inc,bound,next,fr⟩ := step i d h.1 lt
      refine ⟨j,e,m,exec,⟨next,bound⟩,fr,?_⟩
      have room := Nat.mul_le_mul_right (m+2) (by omega : n-j+1 ≤ n-i)
      rw [Nat.succ_mul] at room
      omega)
  have ge : n ≤ i := by simpa [guard _ _ inv] using stop
  obtain rfl := le.antisymm ge
  exact ⟨t,run,inv⟩

theorem Checked.counted (W : Finset M.Address) (I : ℕ → Data M r → Prop)
    (guard : ∀ i d, I i d → b.eval k d = some (decide (i < n)))
    (start : I 0 x)
    (step : ∀ i d, I i d → i < n →
      ∃ t, Checked k c d t m B ∧ I (i+1) t ∧ Frame Set.univ (↑W) d t) :
    ∃ t, Checked k (.loop b c) x t (n*(m+2)+2) (W.card+(B+2)) ∧ I n t := by
  apply Checked.advancing W I guard start
  intro i d inv lt
  obtain ⟨t,run,next,fr⟩ := step i d inv lt
  exact ⟨t,i+1,run,by omega,lt,next,fr⟩

end RAMLib.Clock
