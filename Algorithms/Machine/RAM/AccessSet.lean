module
public import Algorithms.Machine.RAM.Access

/-! Compose instruction predicates and write sets across program blocks. -/
@[expose] public section
namespace RAMLib
open Cslib.GenericRAM
variable {M : Model} {r : ℕ} {k : M.Config} {p q : Code M r}
    {s t : Data M r} {n : ℕ} {W U : Set M.Address}
    {P Q : Op M r → Data M r → Prop}

theorem AtOps.imp (h : AtOps k P p s) (f : ∀ o d, P o d → Q o d) : AtOps k Q p s := by
  induction p generalizing s with
  | skip => trivial
  | op o => exact f o s h
  | seq a b ha hb =>
    rw [AtOps] at h ⊢
    exact ⟨ha h.1,fun d n e => hb (h.2 d n e)⟩
  | branch c a b ha hb =>
    rw [AtOps] at h ⊢
    exact ⟨fun e => ha (h.1 e),fun e => hb (h.2 e)⟩
  | loop _ b hb | loopUntil _ b hb =>
    rw [AtOps] at h ⊢
    exact fun d path e => hb (h d path e)

theorem WritesIn.mono (h : WritesIn k p s W) (le : W ⊆ U) : WritesIn k p s U := by
  apply AtOps.imp h
  intro o d test
  cases o <;> try trivial
  exact fun a eq => le (test a eq)

theorem WritesIn.seq (run : ExecWithin k p s t n) (left : WritesIn k p s W)
    (right : WritesIn k q t U) : WritesIn k (.seq p q) s (W ∪ U) :=
  AtOps.seq run (left.mono Set.subset_union_left) (right.mono Set.subset_union_right)

theorem readOnly.seq (left : readOnly p) (right : readOnly q) : readOnly (.seq p q) := by
  simpa only [readOnly,Cslib.Program.Code.ops,List.all_append,Bool.and_eq_true] using And.intro left right

end RAMLib
