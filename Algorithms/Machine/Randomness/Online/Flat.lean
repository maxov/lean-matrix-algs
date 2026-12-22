module
public import Algorithms.Machine.Randomness.Online.Refine
public import CslibFrontier.Computability.GenericRAM.Structured

/-! Flat algebraic RAM instructions interleaved with calls to the word
generator. The generator has private scratch. Its only effect on the
algebraic RAM is the single destination register. Ordinary instructions
execute by Frontier's `GenericRAM.step`, including address and PC checks. -/
@[expose] public section
namespace RAMLib.Online.Flat
open Cslib GenericRAM GenericRAM.Algebraic
noncomputable section

abbrev CPU (r : ℕ) := GenericRAM.Code real r
abbrev Data (r : ℕ) := GenericRAM.Data real r
abbrev State (r : ℕ) := ℕ × Data r
abbrev Exit (r : ℕ) := (ℕ ⊕ ℝ) × Data r
abbrev Instr (r : ℕ) := GenericRAM.Instr real r ⊕ Fin r
abbrev Program (r : ℕ) := List (Instr r)

variable {r : ℕ} {p : Program r} {s : Source} {pc l : ℕ} {x y : Data r}

def erase : Instr r → GenericRAM.Instr real r
  | .inl op => op
  | .inr i => .op (.copy i i)

def step (s : Source) (p : Program r) (a : State r) : Action s (State r) (Exit r) :=
  match p[a.1]? with
  | some (.inr dst) =>
    if a.1+1 < 2^s.width then .draw (fun j => (a.1+1, a.2.set dst (.inl j.val))) else .fault
  | _ =>
    match GenericRAM.step s.width (p.map erase) ⟨a.1,a.2⟩ with
    | .next b => .next (b.pc,b.data)
    | .halt u => .halt (u,a.2)
    | .fault => .fault

def Path (s : Source) (p : Program r) :=
  Relation.RelatesInSteps (fun x y => step s p x = .next y)

theorem digit {i : Fin r} (h : p[pc]? = some (.inr i)) (ok : pc+1 < 2^s.width) :
    step s p (pc,x) = .draw (fun j => (pc+1, x.set i (.inl j.val))) := by
  simp [step,h,ok]


theorem op {o : Op real r} (h : p[pc]? = some (.inl (.op o))) (ok : pc+1 < 2^s.width)
    (e : o.eval s.width x = some y) :
    step s p (pc,x) = .next (pc+1,y) := by
  have here : pc < 2^s.width := by omega
  simp [step,h,GenericRAM.step,here,erase,e,Outcome.continue,ok]

theorem jump (h : p[pc]? = some (.inl (.jump l))) (here : pc < 2^s.width) (ok : l < 2^s.width) :
    step s p (pc,x) = .next (l,x) := by
  simp [step,h,GenericRAM.step,here,erase,Outcome.continue,ok]

theorem branch {c : Cond real r} {b : Bool} (h : p[pc]? = some (.inl (.branch c l)))
    (here : pc < 2^s.width) (ok : (if b then l else pc+1) < 2^s.width)
    (e : c.eval s.width x = some b) :
    step s p (pc,x) = .next ((if b then l else pc+1),x) := by
  simp [step,h,GenericRAM.step,here,erase,e,Outcome.continue,ok]

theorem halt {i : Fin r} (h : p[pc]? = some (.inl (.halt i))) (ok : pc < 2^s.width)
    (e : real.validMove s.width (x.regs i) = true) :
    step s p (pc,x) = .halt (x.regs i,x) := by
  simp only [real,model] at e
  simp [step,h,GenericRAM.step,ok,erase,e]

/-- Deterministic fragments can be used without translating their proofs. -/
inductive Block (r : ℕ) where
  | cpu (code : CPU r)
  | draw (dst : Fin r)
  | seq (a b : Block r)
  | loop (test : Cond real r) (body : Block r)
  | branch (test : Cond real r) (yes no : Block r)

namespace Block
def size : Block r → ℕ
  | .cpu c => c.size
  | .draw _ => 1
  | .seq a b => a.size + b.size
  | .loop _ c => c.size + 3
  | .branch _ a b => b.size + a.size + 2

def emit : Block r → ℕ → Program r
  | .cpu c, i => (c.assemble i).map Sum.inl
  | .draw j, _ => [.inr j]
  | .seq a b, i => a.emit i ++ b.emit (i+a.size)
  | .loop t c, i =>
    .inl (.branch t (i+2)) :: .inl (.jump (i+c.size+3)) :: c.emit (i+2) ++ [.inl (.jump i)]
  | .branch t a b, i =>
    .inl (.branch t (i+b.size+2)) :: b.emit (i+1) ++
      .inl (.jump (i+b.size+a.size+2)) :: a.emit (i+b.size+2)

@[simp] theorem length (c : Block r) (i : ℕ) : (c.emit i).length = c.size := by
  induction c generalizing i <;> simp_all [emit,size]; omega

def program (c : Block r) (out : Fin r) : Program r := c.emit 0 ++ [.inl (.halt out)]
end Block

structure Placed (s : Source) (p : Program r) (i : ℕ) (c : Block r) : Prop where
  code : Cslib.Program.Contains p i (c.emit i)
  fit : i+c.size < 2^s.width

end
end RAMLib.Online.Flat
