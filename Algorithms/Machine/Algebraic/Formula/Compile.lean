module
public import Algorithms.Machine.Algebraic.Formula.Operations

/-! Compile a bounded-depth arithmetic expression to fixed code.
Registers 26 through 31 hold the inputs. A binary node reserves one
register immediately above its right subtree's temporaries, after the
left subtree has finished. The output is in register zero. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Formula
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

inductive Expr
  | num (q : ℚ)
  | input (i : Fin 6)
  | call (f : Unary) (x : Expr)
  | bin (o : Binary) (x y : Expr)

def Expr.eval (n : ℕ) (v : Fin 6 → ℝ) : Expr → ℝ
  | .num q => q
  | .input i => v i
  | .call f x => f.eval n (x.eval n v)
  | .bin o x y => o.eval (x.eval n v) (y.eval n v)

def Expr.cost (n : ℕ) : Expr → ℕ
  | .num _ | .input _ => 1
  | .call f x => x.cost n + f.cost n
  | .bin o x y => x.cost n + 1 + y.cost n + o.cost

def Expr.depth : Expr → ℕ
  | .num _ | .input _ => 0
  | .call _ x => x.depth
  | .bin _ x y => max x.depth (y.depth+1)

def src (i : Fin 6) : Fin 32 := ⟨26+i.val,by omega⟩
def slot (d : ℕ) : Fin 32 := ⟨10+d%16,by omega⟩
def bank := Registers.initial (show 10 ≤ 32 by decide)

def Expr.code : Expr → Code real 32
  | .num q => .op (.const 0 (.rational q))
  | .input i => .op (.copy 0 (src i))
  | .call f x => .seq x.code (Registers.rename bank f.code)
  | .bin o x y =>
    let i := slot y.depth
    .seq (.seq (.seq x.code (.op (.copy i 0))) y.code) (o.code i)

variable {s t : Data real 32} {n w d k : ℕ} {v : Fin 6 → ℝ}

structure Inputs (n : ℕ) (v : Fin 6 → ℝ) (s : Data real 32) : Prop where
  len : s.regs 1 = .inl n
  arg : ∀ i, s.regs (src i) = .inr (v i)

theorem keep (h : Inputs n v s) (f : Frame (scratch d) ∅ s t) (le : d ≤ 16) :
    Inputs n v t := by
  refine ⟨(f.reg 1 (by simp [scratch])).trans h.len,fun i =>
    (f.reg (src i) ?_).trans (h.arg i)⟩
  simp [scratch,src]
  omega

theorem widen (f : Frame (scratch k) ∅ s t) (le : k ≤ d) : Frame (scratch d) ∅ s t :=
  f.mono (fun _ h => ⟨h.1,h.2.trans_le (Nat.add_le_add_left le _)⟩) Set.Subset.rfl

theorem Unary.run (f : Unary) {x : ℝ} (arg : s.regs 0 = .inr x) (len : s.regs 1 = .inl n)
    (wide : 1 < 2^w) (fit : n < 2^w) :
    ∃ t, Exec w (Registers.rename bank f.code) s t (f.cost n) ∧
      t.regs 0 = .inr (f.eval n x) ∧ Frame (scratch 0) ∅ s t := by
  obtain ⟨u,h,a,b,c⟩ := f.spec (s := Registers.view bank s) (x := x) arg len wide fit
  obtain ⟨t,e,eq,rest⟩ := Registers.invoke (x := s) (by decide : 10 ≤ 32) h
  have ra := congrArg (fun z => z.regs 0) eq
  have rb := congrArg (fun z => z.regs 1) eq
  have rc := congrArg Data.mem eq
  refine ⟨_,e,ra.trans a,fun i hi => ?_,fun i _ => congrFun (rc.trans c) i⟩
  by_cases he : i = 1
  · subst i; exact (rb.trans b).trans len.symm
  exact rest i (le_of_not_gt fun lt => hi ⟨he,lt⟩)

theorem Expr.spec (e : Expr) (input : Inputs n v s) (wide : 1 < 2^w) (fit : n < 2^w)
    (room : e.depth ≤ 16) :
    ∃ t, Exec w e.code s t (e.cost n) ∧ t.regs 0 = .inr (e.eval n v) ∧
      Frame (scratch e.depth) ∅ s t := by
  have z : (0 : Fin 32) ∈ scratch 0 := ⟨by decide,by decide⟩
  induction e generalizing s with
  | num q => exact ⟨_,exec_rational w q,rfl,changed z _⟩
  | input i => exact ⟨_,exec_realCopy (input.arg i),rfl,changed z _⟩
  | call f x ih =>
    obtain ⟨t,h,a,b⟩ := ih input room
    obtain ⟨u,e,r,g⟩ := f.run a (keep input b room).len wide fit
    exact ⟨_,h.seq e,r,b.trans (widen g (Nat.zero_le _))⟩
  | bin o x y ihx ihy =>
    rw [depth] at room
    let d := max x.depth (y.depth+1)
    let i := slot y.depth
    have hi : i.val = 10+y.depth := by unfold i slot; simp [Nat.mod_eq_of_lt (show y.depth < 16 by omega)]
    have inc : i ∈ scratch d := ⟨by omega,by unfold d; omega⟩
    obtain ⟨t,h,a,b⟩ := ihx input (by omega)
    have frame := (widen b (le_max_left _ (y.depth+1))).trans (changed inc (.inr (x.eval n v)))
    obtain ⟨u,e,r,g⟩ := ihy (keep input frame room) (by omega)
    have left : u.regs i = .inr (x.eval n v) := by
      rw [g.reg i (fun h => (Nat.not_lt_of_ge hi.ge) h.2)]
      simp [Data.set]
    obtain ⟨_,op,res,f⟩ := o.spec w (by omega) left r
    exact ⟨_,((h.seq (exec_realCopy a)).seq e).seq op,res,
      (frame.trans (widen g (by omega))).trans (widen f (Nat.zero_le _))⟩

end RAMLib.Algebraic.Formula
