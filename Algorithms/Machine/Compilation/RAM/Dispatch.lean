import Algorithms.Machine.Compilation.RAM.Conditional

/-! The compiled table is fixed by the instruction list. A live
cursor holds a program counter. After halt it holds the return
register index, with the final memory and registers unchanged. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w : ℕ}

abbrev Cursor := ℕ × Store

def state (c : Cursor) : State M r := ⟨c.1,decode c.2⟩

def instruction (i : ℕ) : Instr M r → Store → Bool × Cursor
  | .op o, s => (true,i+1,update o s)
  | .jump j, s => (true,j,s)
  | .branch c j, s => (true,if test c s then j else i+1,s)
  | .halt a, s => (false,a.val,s)

open Proc in
def instructionCode (i : ℕ) : (o : Instr M r) → Proc (instruction i o)
  | .op o => (const _ true).pair ((const _ (i+1)).pair (updateCode o))
  | .jump j => (const _ true).pair ((const _ j).pair (self _))
  | .branch c j => (const _ true).pair
      (((testCode c).cond (const _ j) (const _ (i+1))).pair (self _))
  | .halt a => (const _ false).pair ((const _ a.val).pair (self _))

def dispatch : Program M r → ℕ → Cursor → Bool × Cursor
  | [],_,c => (false,c)
  | o::p,i,c => if c.1 = i then instruction i o c.2 else dispatch p (i+1) c

open Proc in
def dispatchCode : (p : Program M r) → (i : ℕ) → Proc (dispatch p i)
  | [],_ => (const Cursor false).pair (self _)
  | o::p,i =>
    (((fst ℕ Store).eq (const _ i)).cond ((snd _ _).thenDo (instructionCode i o))
      (dispatchCode p (i+1))).change (by intro; simp [dispatch])

theorem dispatch_eq {p : Program M r} {o} (h : p[n]? = some o) (i : ℕ) (s : Store) :
    dispatch p i (i+n,s) = instruction (i+n) o s := by
  induction p generalizing i n with
  | nil => simp at h
  | cons a p ih =>
    cases n with
    | zero => simp at h; subst a; simp [dispatch]
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      rw [dispatch,ite_eq_right (by dsimp; omega),show i+(n+1) = i+1+n by omega]
      exact ih h _

end
end BitComplexity.Wire.RAM
