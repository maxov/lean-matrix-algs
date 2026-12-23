module
public import Computation.RAM.Access
public import Computation.RAM.Registers

/-! Access specifications follow a successful subroutine call into a
larger register bank. Memory addresses do not change under renaming. -/
public section
namespace RAMLib
open Cslib.GenericRAM Registers
variable {M : Model} {k : M.Config} {r q n : ℕ} {c : Code M r}
    {x : Data M q} {y : Data M r} {W : Set M.Address}

theorem AtOps.rename {P : Op M r → Data M r → Prop} {Q : Op M q → Data M q → Prop}
    (f : Fin r ↪ Fin q) (run : Exec k c (view f x) y n) (h : AtOps k P c (view f x))
    (step : ∀ o s, P o s → Q (op f o) (merge f x s)) :
    AtOps k Q (Registers.rename f c) x := by
  have lift {b : Code M r} {s t : Data M r} {m : ℕ} (e : Exec k b s t m) :
      Exec k (Registers.rename f b) (merge f x s) (merge f x t) m := by
    exact Cslib.Program.Exec.map (J := instructionSet (M := M) k q)
      (op := op f) (test := test f) (state := merge f x)
      (fun o a b h => by
        change Op.eval k o a = some b at h
        change (op f o).eval _ _ = some _
        rw [op_eval,h]
        rfl)
      (fun t a => by change _ = some true ↔ _ = some true; rw [test_eval]) e
      (fun _ t a => by change _ = some false → _ = some false; rw [test_eval]; exact id)
  suffices AtOps k Q (Registers.rename f c) (merge f x (view f x)) by
    rwa [merge_view] at this
  refine Cslib.Program.Exec.rec (I := instructionSet (M := M) k r)
    (motive := fun b s _ _ _ => AtOps k P b s → AtOps k Q (Registers.rename f b) (merge f x s))
    (@fun _ _ => trivial) (@fun o s _ _ a => step o s a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ run h
  · intro a b _ _ _ _ _ e _ left right ok
    rw [AtOps] at ok
    exact AtOps.seq (lift e).within (left ok.1) (right (ok.2 _ _ e))
  · intro t a b s _ _ yes _ ih ok
    simp only [Registers.rename,Cslib.Program.Code.map,AtOps,test_eval] at ok ⊢
    exact ⟨fun _ => ih (ok.1 yes),fun no => by rw [yes] at no; contradiction⟩
  · intro t a b s _ _ no _ ih ok
    simp only [Registers.rename,Cslib.Program.Code.map,AtOps,test_eval] at ok ⊢
    exact ⟨fun yes => by rw [no] at yes; contradiction,fun _ => ih (ok.2 no)⟩
  all_goals
    first
    | intro t b s a d m l g e _ body rest ok
      rw [AtOps] at ok
      have next := rest (by rw [AtOps]; exact fun z reach => ok z (.head ⟨g,m,e⟩ reach))
      simp only [Registers.rename,Cslib.Program.Code.map,AtOps] at next ⊢
      intro z path flag
      rcases path.cases_head with rfl|⟨u,⟨_,_,first⟩,tail⟩
      · exact body (ok _ .refl g)
      have eq := ((lift e).unique first).1
      subst u
      exact next z tail flag
    | intro t b s g _
      simp only [Registers.rename,Cslib.Program.Code.map,AtOps]
      intro z path flag
      rcases path.cases_head with rfl|⟨u,⟨head,_⟩,_⟩
      · rw [test_eval,g] at flag
        contradiction
      rw [test_eval,g] at head
      contradiction

theorem WritesIn.rename (f : Fin r ↪ Fin q) (run : Exec k c (view f x) y n)
    (h : WritesIn k c (view f x) W) : WritesIn k (Registers.rename f c) x W := by
  apply AtOps.rename f run h
  intro o s ok
  cases o <;> simp only [op,writeAllowed,Registers.read] at ok ⊢
  exact ok

end RAMLib
