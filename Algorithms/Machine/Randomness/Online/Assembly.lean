module
public import Algorithms.Machine.Randomness.Online.Flat
import all CslibFrontier.Computability.GenericRAM.Structured

/-! Embed any verified deterministic block into a program containing
source requests, preserving the entire path and exact step count. -/
@[expose] public section
namespace RAMLib.Online.Flat
open Cslib GenericRAM GenericRAM.Algebraic Cslib.Program
open Relation
noncomputable section

variable {r : ℕ} {p : Program r} {s : Source} {i n : ℕ} {x y : Data r}
  {a b : Block r} {t : Cond real r} {c : CPU r}

namespace Placed

theorem top (a : Block r) (out : Fin r) (h : a.size < 2^s.width) :
    Placed s (a.program out) 0 a := ⟨⟨[],_,rfl,rfl⟩,by omega⟩

theorem left (h : Placed s p i (.seq a b)) : Placed s p i a := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit
  exact ⟨code.append_left,by omega⟩

theorem right (h : Placed s p i (.seq a b)) : Placed s p (i+a.size) b := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit
  exact ⟨by simpa using code.append_right,by omega⟩

theorem request {j : Fin r} (h : Placed s p i (.draw j)) :
    step s p (i,x) = .draw (fun d => (i+1,x.set j (.inl d.val))) :=
  digit h.code.head h.fit

theorem body (h : Placed s p i (.loop t a)) : Placed s p (i+2) a := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit
  exact ⟨code.cons_tail.cons_tail.append_left,by omega⟩

theorem enter (h : Placed s p i (.loop t a)) (yes : t.eval s.width x = some true) :
    step s p (i,x) = .next (i+2,x) := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit
  exact branch (b := true) code.head (by omega) (by simp; omega) yes

theorem back (h : Placed s p i (.loop t a)) :
    step s p (i+2+a.size,x) = .next (i,x) := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit
  exact jump (by simpa using code.cons_tail.cons_tail.append_right.head) (by omega) (by omega)

theorem exit (h : Placed s p i (.loop t a)) (no : t.eval s.width x = some false) :
    Path s p (i,x) (i+(Block.loop t a).size,x) 2 := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit ⊢
  rw [← Nat.add_assoc i]
  exact (RelatesInSteps.single (r := fun u v => step s p u = .next v)
    (branch (b := false) code.head (by omega) (by simp; omega) no)).tail _ _ _ _
    (jump code.cons_tail.head (by simp; omega) (by omega))

theorem yes (h : Placed s p i (.branch t a b)) : Placed s p (i+b.size+2) a := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit
  have hc := code.cons_tail.append_right.cons_tail
  rw [Block.length,show i+1+b.size+1 = i+b.size+2 by omega] at hc
  exact ⟨hc,by omega⟩

theorem no (h : Placed s p i (.branch t a b)) : Placed s p (i+1) b := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit
  exact ⟨code.cons_tail.append_left,by omega⟩

theorem take (h : Placed s p i (.branch t a b)) (e : t.eval s.width x = some true) :
    step s p (i,x) = .next (i+b.size+2,x) := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit
  exact branch (b := true) code.head (by omega) (by simp; omega) e

theorem skip (h : Placed s p i (.branch t a b)) (e : t.eval s.width x = some false) :
    step s p (i,x) = .next (i+1,x) := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit
  exact branch (b := false) code.head (by omega) (by simp; omega) e

theorem past (h : Placed s p i (.branch t a b)) :
    step s p (i+1+b.size,x) = .next (i+(Block.branch t a b).size,x) := by
  obtain ⟨code,fit⟩ := h
  rw [Block.emit] at code
  rw [Block.size] at fit ⊢
  simp only [← Nat.add_assoc] at fit ⊢
  exact jump (by simpa using code.cons_tail.append_right.head) (by omega) fit

private theorem cpu_path (exec : Exec s.width c x y n)
    (fit : i+c.size < 2^s.width)
    (code : Contains p i ((c.assemble i).map Sum.inl)) :
    Path s p (i,x) (i+c.size,y) n := by
  unfold Path
  refine Cslib.Program.Exec.rec (I := instructionSet (M := real) s.width r)
    (motive := fun c x y n _ => ∀ {i}, i+c.size < 2^s.width →
      Contains p i ((GenericRAM.Code.assemble c i).map Sum.inl) →
        Relation.RelatesInSteps (fun a b => step s p a = .next b) (i,x) (i+c.size,y) n)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ exec fit code
  · intro _ _ _ _; exact .refl _
  · intro _ _ _ e i fit code; exact .single (op code.head fit e)
  · intro a b _ _ _ _ _ _ _ ha hb i fit code
    simp only [GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width,Cslib.Program.Code.assemble,List.map_append] at code
    simp only [← GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width] at code
    rw [Cslib.Program.Code.size,← Nat.add_assoc] at fit ⊢
    exact (ha (by omega) code.append_left).trans (hb fit (by simpa using code.append_right))
  · intro t a b x y n e _ ih i fit code
    simp only [GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width,Cslib.Program.Code.assemble,List.map_append,List.map_cons] at code
    simp only [← GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width] at code
    have tail := code.cons_tail.append_right.cons_tail
    simp only [List.length_map,GenericRAM.Code.length_assemble] at tail
    rw [show i+1+b.size+1 = i+b.size+2 by omega] at tail
    simp only [Cslib.Program.Code.size] at fit ⊢
    have go : step s p (i,x) = .next (i+b.size+2,x) :=
      branch (b := true) code.head (by omega) (by simp; omega) e
    have path := ih (i := i+b.size+2) (by omega) tail
    rw [show i+b.size+2+a.size = i+(b.size+a.size+2) by omega] at path
    exact .head _ _ _ _ go path
  · intro t a b x y n e _ ih i fit code
    simp only [GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width,Cslib.Program.Code.assemble,List.map_append,List.map_cons] at code
    simp only [← GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width] at code
    simp only [Cslib.Program.Code.size] at fit ⊢
    have go : step s p (i,x) = .next (i+1,x) :=
      branch (b := false) code.head (by omega) (by simp; omega) e
    have path := ih (i := i+1) (by omega) code.cons_tail.append_left
    have last : step s p (i+1+b.size,y) = .next (i+b.size+a.size+2,y) :=
      jump (by simpa using code.cons_tail.append_right.head) (by omega) (by omega)
    simp only [← Nat.add_assoc] at *
    exact (RelatesInSteps.head (r := fun u v => step s p u = .next v) _ _ _ _ go path).tail _ _ _ _ last
  · intro t b x e i fit code
    simp only [GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width,Cslib.Program.Code.assemble,List.map_append,List.map_cons] at code
    simp only [← GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width] at code
    simp only [Cslib.Program.Code.size,← Nat.add_assoc] at fit ⊢
    have go : step s p (i,x) = .next (i+1,x) :=
      branch (b := false) code.head (by omega) (by simp; omega) e
    exact (RelatesInSteps.single (r := fun u v => step s p u = .next v) go).tail _ _ _ _
      (jump code.cons_tail.head (by omega) fit)
  · intro t b x y z m n e _ _ ih more i fit code
    have rest := more fit code
    simp only [GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width,Cslib.Program.Code.assemble,List.map_append,List.map_cons,
      List.map_nil] at code
    simp only [← GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width] at code
    simp only [Cslib.Program.Code.size] at fit
    have go : step s p (i,x) = .next (i+2,x) :=
      branch (b := true) code.head (by omega) (by simp; omega) e
    have path := ih (i := i+2) (by omega) code.cons_tail.cons_tail.append_left
    have last : step s p (i+2+b.size,y) = .next (i,y) :=
      jump (by simpa using code.cons_tail.cons_tail.append_right.head) (by omega) (by omega)
    have first := (RelatesInSteps.head (r := fun u v => step s p u = .next v) _ _ _ _ go path).tail _ _ _ _ last
    simpa only [show m+1+1+n = m+n+2 by omega] using first.trans rest
  · intro t b x e i fit code
    simp only [GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width,Cslib.Program.Code.assemble,List.map_append,List.map_cons] at code
    simp only [← GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width] at code
    simp only [Cslib.Program.Code.size,← Nat.add_assoc] at fit ⊢
    exact .single (branch (b := true) code.head (by omega) fit e)
  · intro t b x y z m n e _ _ ih more i fit code
    have rest := more fit code
    simp only [GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width,Cslib.Program.Code.assemble,List.map_append,List.map_cons,
      List.map_nil] at code
    simp only [← GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width] at code
    simp only [Cslib.Program.Code.size] at fit
    have go : step s p (i,x) = .next (i+1,x) :=
      branch (b := false) code.head (by omega) (by simp; omega) e
    have path := ih (i := i+1) (by omega) code.cons_tail.append_left
    have last : step s p (i+1+b.size,y) = .next (i,y) :=
      jump (by simpa using code.cons_tail.append_right.head) (by omega) (by omega)
    have first := (RelatesInSteps.head (r := fun u v => step s p u = .next v) _ _ _ _ go path).tail _ _ _ _ last
    simpa only [show m+1+1+n = m+n+2 by omega] using first.trans rest

theorem cpu (h : Placed s p i (.cpu c)) (e : Exec s.width c x y n) :
    Path s p (i,x) (i+c.size,y) n :=
  cpu_path e h.fit h.code

end Placed
end
end RAMLib.Online.Flat
