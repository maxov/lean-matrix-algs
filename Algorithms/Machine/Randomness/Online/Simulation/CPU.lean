module
public import Algorithms.Machine.Randomness.Online.Simulation.Control
import all CslibFrontier.Computability.GenericRAM.Structured

/-! Replacing individual CPU instructions inside online blocks. -/
@[expose] public section
noncomputable section
namespace RAMLib.Online.Flat
open Cslib Cslib.GenericRAM.Algebraic
variable {s : Source} {r q : ℕ} {R : Data r → Data q → Prop}
    {p : Trial r} {z : Trial q} {i j H K B D L N M : ℕ} {a b : Block r} {c d : Block q}
    {x x' : Data r} {y y' : Data q}
    {f : GenericRAM.Cond real r} {g : GenericRAM.Cond real q}
    {u v : CPU r} {w l : CPU q} {prog : Program r}

namespace Placed

theorem cpuSeq (h : Placed s prog i (.cpu (.seq u v))) :
    Placed s prog i (.seq (.cpu u) (.cpu v)) := by
  refine ⟨?_,h.fit⟩
  simpa only [Block.emit,Block.size,GenericRAM.Code.assemble,Cslib.Program.Code.assemble,
    List.map_append] using h.code

theorem cpuBranch (h : Placed s prog i (.cpu (.branch f u v))) :
    Placed s prog i (.branch f (.cpu u) (.cpu v)) := by
  refine ⟨?_,h.fit⟩
  simpa only [Block.emit,Block.size,GenericRAM.Code.assemble,Cslib.Program.Code.assemble,
    List.map_append,List.map_cons] using h.code

theorem cpuLoop (h : Placed s prog i (.cpu (.loop f u))) :
    Placed s prog i (.loop f (.cpu u)) := by
  refine ⟨?_,h.fit⟩
  simpa only [Block.emit,Block.size,GenericRAM.Code.assemble,Cslib.Program.Code.assemble,
    List.map_append,List.map_cons,List.map_nil] using h.code

theorem untilCycle (h : Placed s prog i (.cpu (.loopUntil f u))) :
    Cycle s prog i (i+1) (i+(u.size+2)) f (.cpu u) false 1 := by
  obtain ⟨code,fit⟩ := h
  simp only [Block.emit,GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width,
    Cslib.Program.Code.assemble,List.map_append,List.map_cons,List.map_nil] at code
  simp only [← GenericRAM.Code.assemble_eq_flatMachine (M := real) (r := r) _ _ s.width] at code
  simp only [Block.size,Cslib.Program.Code.size] at fit
  refine ⟨⟨code.cons_tail.append_left,by rw [Block.size]; omega⟩,?_,?_,?_,?_⟩
  · exact fun e => branch_fault code.head (by omega) e
  · exact fun e => branch (b := false) code.head (by omega) (by simp; omega) e
  · intro x
    rw [Block.size]
    exact jump (by simpa using code.cons_tail.append_right.head) (by omega) (by omega)
  · intro x e
    rw [← Nat.add_assoc]
    exact .single (branch (b := true) code.head (by omega) (by simp; omega) e)
end Placed

namespace Sim
theorem skip : Sim s R (.cpu .skip) (.cpu .skip) D 0 := by
  intro p z i j _ _ H K B _ _ tail
  exact tail

theorem op {o : GenericRAM.Op real r}
    (run : ∀ x y, R x y → ∀ t, GenericRAM.Exec s.width (.op o) x t 1 →
      ∃ v, GenericRAM.ExecWithin s.width w y v D ∧ R t v) :
    Sim s R (.cpu (.op o)) (.cpu w) D 0 := by
  intro p z i j src dst H K B pos ok tail x y h
  cases e : o.eval s.width x with
  | none =>
    have fit : i+1 < 2^s.width := src.fit
    exact .fault (op_fault src.code.head (by omega) e)
  | some t =>
    have ex : GenericRAM.Exec s.width (.op o) x t 1 := .op e
    obtain ⟨v,⟨n,le,hv⟩,rel⟩ := run x y h t ex
    exact .paths (src.cpu ex) (dst.cpu hv) (Nat.le_succ _) (by omega) (tail _ _ rel)

theorem cpuSeq (left : Sim s R (.cpu u) (.cpu w) D 0) (right : Sim s R (.cpu v) (.cpu l) D 0) :
    Sim s R (.cpu (.seq u v)) (.cpu (.seq w l)) D 0 := by
  intro p z i j src dst H K B pos ok tail
  exact (left.seq right) src.cpuSeq dst.cpuSeq pos ok tail

theorem cpuBranch (tests : Tests s R f g) (yes : Sim s R (.cpu u) (.cpu w) D 0)
    (no : Sim s R (.cpu v) (.cpu l) D 0) :
    Sim s R (.cpu (.branch f u v)) (.cpu (.branch g w l)) D 0 := by
  intro p z i j src dst H K B pos ok tail
  exact (branch tests yes no) src.cpuBranch dst.cpuBranch pos ok tail

theorem cpuLoop (tests : Tests s R f g) (body : Sim s R (.cpu u) (.cpu w) D 0) :
    Sim s R (.cpu (.loop f u)) (.cpu (.loop g w)) D 0 := by
  intro p z i j src dst H K B pos ok tail
  exact src.cpuLoop.cycle.compare dst.cpuLoop.cycle tests body ok pos tail

theorem cpuUntil (tests : Tests s R f g) (body : Sim s R (.cpu u) (.cpu w) D 0) :
    Sim s R (.cpu (.loopUntil f u)) (.cpu (.loopUntil g w)) D 0 := by
  intro p z i j src dst H K B pos ok tail
  exact src.untilCycle.compare dst.untilCycle tests body ok pos tail

end Sim
end RAMLib.Online.Flat
