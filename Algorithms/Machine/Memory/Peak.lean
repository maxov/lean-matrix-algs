module
public import Algorithms.Machine.Memory.Checkpoint
import all CslibFrontier.Computability.GenericRAM.Structured

/-! Peak storage inside a repeated loop. Frames restrict what survives
an iteration. The cost of a single iteration bounds transient changes.
Both claims apply to intermediate states of the assembled program. -/
@[expose] public section
namespace RAMLib.Clock
open Cslib.GenericRAM
variable {M : Model} {r n j m B : ℕ} {k : M.Config} {p : Program M r}
    {s t u : State M r} {x y z : Data M r} {c d : Code M r}

def Local (k : M.Config) (c : Code M r) (x : Data M r) (n B : ℕ) :=
  ∀ pre post : Program M r, Space k (pre ++ c.assemble pre.length ++ post) n ⟨pre.length,x⟩ B

theorem Local.combine {A : ℕ} (first : Local k c x n A) (h : Exec k c x y n) (tail : Local k d y m B) :
    Local k (.seq c d) x (n+m) (A+B) := by
  intro pre post i hi t run
  let l := pre ++ c.assemble pre.length
  let rest := d.assemble l.length ++ post
  have eq : pre ++ Code.assemble (.seq c d) pre.length ++ post =
      pre ++ c.assemble pre.length ++ rest := by
    unfold rest
    rw [show l.length = pre.length+c.size by simp [l]]
    simp [Code.assemble,Cslib.Program.Code.assemble]
  rw [eq] at run
  by_cases small : i ≤ n
  · obtain ⟨W,card,fr⟩ := first pre rest _ small _ run
    exact ⟨W,by omega,fr⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
  obtain ⟨u,left,right⟩ := split_prefix run
  have atEnd := checkpoint h pre rest (j := 0) left
  rw [← Relation.RelatesInSteps.zero_iff.mp atEnd] at left right
  have len : l.length = pre.length+c.size := by simp [l]
  rw [← len] at right
  unfold rest at right
  rw [← List.append_assoc] at right
  obtain ⟨U,hu,f⟩ := first pre rest _ le_rfl _ left
  obtain ⟨V,hv,g⟩ := tail l post j (by omega) _ right
  exact ⟨U ∪ V,(Finset.card_union_le ..).trans (by omega),by simpa using f.union g⟩

theorem Local.of_time (k : M.Config) (c : Code M r) (x : Data M r) (n : ℕ) :
    Local k c x n n := by
  intro pre post j le t run
  obtain ⟨W,card,fr⟩ := prefix_space run
  exact ⟨W,card.trans le,fr⟩

theorem Local.seq (h : Exec k c x y n) (tail : Local k d y m B) :
    Local k (.seq c d) x (n+m) (n+B) :=
  Local.combine (Local.of_time k c x n) h tail

theorem Local.extra (h : Local k c x n B) (m : ℕ) :
    Local k c x (n+m) (B+m) := by
  intro pre post i hi t run
  by_cases small : i ≤ n
  · obtain ⟨W,card,fr⟩ := h pre post _ small _ run
    exact ⟨W,by omega,fr⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
  obtain ⟨u,left,right⟩ := split_prefix run
  obtain ⟨U,hu,f⟩ := h pre post _ le_rfl _ left
  obtain ⟨V,hv,g⟩ := prefix_space right
  exact ⟨U ∪ V,(Finset.card_union_le ..).trans (by omega),by simpa using f.union g⟩

theorem Local.finish (h : Local k c x n B) (ex : Exec k c x y n) (ret : Fin r)
    (pc : ∀ i ≤ c.size, M.validPC k i = true) (ok : M.validMove k (y.regs ret) = true)
    (fuel : ℕ) : Space k (c.program ret) fuel ⟨0,x⟩ B := by
  have hs := h [] [.halt ret]
  simp only [List.length_nil,List.nil_append] at hs
  intro i _ t run
  apply hs i _ t run
  by_contra! lt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [Nat.succ_eq_add_one,Nat.add_assoc] at run
  have check := checkpoint ex [] [.halt ret]
  simp only [List.length_nil,List.nil_append,Nat.zero_add] at check
  obtain ⟨u,first,_⟩ := split_prefix (n := 1) (check run)
  obtain ⟨_,eq,step⟩ := Relation.RelatesInSteps.succ_iff.mp first
  erw [← Relation.RelatesInSteps.zero_iff.mp eq,Next,c.step_halt _ _ (pc _ le_rfl) ok] at step
  contradiction

end RAMLib.Clock

namespace RAMLib.Clock
open Cslib.GenericRAM
variable {M : Model} {r n j m B : ℕ} {k : M.Config} {p : Program M r}
    {s t u : State M r} {x y z : Data M r} {c d : Code M r}

theorem Local.append (h : Local k c x n B) (d : Code M r) (m : ℕ) :
    Local k (.seq c d) x (n+m) (B+m) := by
  intro pre post
  have eq : pre ++ Code.assemble (.seq c d) pre.length ++ post =
      pre ++ c.assemble pre.length ++ (d.assemble (pre.length+c.size) ++ post) := by
    simp [Code.assemble,Cslib.Program.Code.assemble]
  rw [eq]
  exact h.extra m pre _

theorem along {W : Finset M.Address} {x : Data M r} (f : Frame Set.univ (↑W) x s.data)
    (h : Runs k p s t j) (le : j ≤ B) :
    ∃ U : Finset M.Address, U.card ≤ W.card+B ∧ Frame Set.univ (↑U) x t.data := by
  obtain ⟨V,hv,g⟩ := prefix_space h
  exact ⟨W ∪ V,(Finset.card_union_le ..).trans (by omega),by simpa using f.union g⟩

/-- Iterations may have different costs and arbitrarily many transient
writes. Only W can differ across a boundary. -/
theorem loop {b : Cond M r} {N : ℕ} (W : Finset M.Address) (I : ℕ → Data M r → Prop)
    (start : I 0 x)
    (done : ∀ y, I N y → b.eval k y = some false)
    (advance : ∀ i < N, ∀ y, I i y → b.eval k y = some true ∧
      ∃ z j, j ≤ B ∧ Exec k c y z j ∧ I (i+1) z ∧ Frame Set.univ (↑W) y z) :
    ∃ t n, Exec k (.loop b c) x t n ∧ I N t ∧ Local k (.loop b c) x n (W.card+(B+2)) := by
  let code : Code M r := .loop b c
  let Safe (s : Data M r) :=
    ∃ U : Finset M.Address, U.card ≤ W.card+(B+2) ∧ Frame Set.univ (↑U) x s
  suffices ∀ left i, i+left = N → ∀ y, I i y → Frame Set.univ (↑W) x y →
      ∃ t n, Exec k code y t n ∧ I N t ∧
        ∀ (pre post : Program M r) l, l ≤ n → ∀ u,
          Runs k (pre ++ code.assemble pre.length ++ post) ⟨pre.length,y⟩ u l → Safe u.data
      from this N 0 (Nat.zero_add _) x start (.refl _)
  intro left
  induction left with
  | zero =>
    intro i eq y h f
    rw [Nat.add_zero] at eq
    subst i
    exact ⟨y,2,.loop_exit (done y h),h,fun _ _ _ hl _ run => along f run (by omega)⟩
  | succ left ih =>
    intro i eq y h f
    obtain ⟨test,z,j,le,body,next,fr⟩ := advance i (by omega) y h
    obtain ⟨t,n,rest,last,safe⟩ := ih (i+1) (by omega) z next (f.trans fr)
    refine ⟨t,j+n+2,.loop_iter test body rest,last,?_⟩
    intro pre post l hl u run
    by_cases small : l ≤ j+2
    · exact along f run (by omega)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
    exact safe pre post a (by omega) u (loop_checkpoint test body pre post run)

end RAMLib.Clock
