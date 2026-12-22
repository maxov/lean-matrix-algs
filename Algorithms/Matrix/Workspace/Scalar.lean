import Algorithms.Machine.Algebraic.Winner
import Algorithms.Matrix.Vector.Dot
import Algorithms.Matrix.Workspace.Reserved

/-! Return a scalar from a small kernel into any saved register. All parameters remain available until the return instruction. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def scalar (args : List (Reg × Slot)) (body : Block) (src : Reg) (dest : Slot) : Program :=
  .seq (invokeWith args body) (.op (.copy (saved 24 dest) (localReg 64 src)))

theorem scalar_where {args : List (Reg × Slot)} {body : Block} {src : Reg} (Q : ℝ → Prop)
    (h : Ready w a s) (dest : Slot) (nd : (args.map Prod.fst).Nodup)
    (P : (ℕ → ℕ ⊕ ℝ) → Prop)
    (call : ∀ d : D, d.mem = s.mem →
      args.map (fun a => d.regs a.1) = args.map (fun a => get s a.2) →
      ∃ e, ExecWithin w body d e b ∧ (∃ v, e.regs src = .inr v ∧ Q v) ∧ P e.mem) :
    ∃ u v, ExecWithin w (scalar args body src dest) s (put u dest v) (args.length+b+1) ∧
      Q v ∧ get u = get s ∧ P u.mem := by
  obtain ⟨u,run,regs,⟨v,val,hv⟩,out⟩ := invokeWith_spec (P := fun e => (∃ v, e.regs src = .inr v ∧ Q v) ∧ P e.mem)
    (args := args) (body := body) (cost := b) h.valid nd call
  have atSrc : u.regs (localReg 64 src) = .inr v := val
  exact ⟨u,v,run.seq (exec_realCopy (b := saved 24 dest) atSrc).within,hv,regs,out⟩

theorem scalar_spec {args : List (Reg × Slot)} {body : Block} {src : Reg} {v : ℝ}
    (h : Ready w a s) (dest : Slot) (nd : (args.map Prod.fst).Nodup)
    (P : (ℕ → ℕ ⊕ ℝ) → Prop)
    (call : ∀ d : D, d.mem = s.mem →
      args.map (fun a => d.regs a.1) = args.map (fun a => get s a.2) →
      ∃ e, ExecWithin w body d e b ∧ e.regs src = .inr v ∧ P e.mem) :
    ∃ u, ExecWithin w (scalar args body src dest) s (put u dest v) (args.length+b+1) ∧
      get u = get s ∧ P u.mem := by
  obtain ⟨u,_,run,rfl,regs,out⟩ := scalar_where (args := args) (body := body) (src := src)
    (b := b) (fun y => v = y) h dest nd P (by
      intro d mem setup
      obtain ⟨e,run,res,ok⟩ := call d mem setup
      exact ⟨e,run,⟨v,res,rfl⟩,ok⟩)
  exact ⟨u,run,regs,out⟩

def total (p : Slot) (i : Page) (dest : Slot) : Program :=
  scalar [(1,33),(2,p),(4,slot i)] Kernel.sum 11 dest

theorem total_spec (h : Ready w a s) (len : get s p = .inl n) (v : Stored a s i x) (dest : Slot) :
    ∃ u, ExecWithin w (total p i dest) s (put u dest (∑ j, x j)) (3+(1+(1+(n*6+2)))+1) ∧
      get u = get s ∧ u.mem = s.mem := by
  apply scalar_spec h dest (by simp only [List.map_cons,List.map_nil]; decide) (fun mem => mem = s.mem)
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr] at setup
  obtain ⟨o,k,b,_⟩ := setup
  have := v.size
  have := h.room i
  obtain ⟨e,run,out,_,same⟩ := Kernel.sum_spec (x := x) ⟨o,k.trans len⟩ b (by omega : n < 2^w)
    (by omega) (fun j => (congrFun mem _).trans (v.data j))
  exact ⟨e,run,out,same.trans mem⟩

def inner (p : Slot) (i j : Page) (dest : Slot) : Program :=
  scalar [(1,33),(2,p),(4,slot i),(5,slot j)] Kernel.dot 11 dest

theorem inner_spec (h : Ready w a s) (len : get s p = .inl n)
    (lhs : Stored a s i x) (rhs : Stored a s j y) (dest : Slot) :
    ∃ u, ExecWithin w (inner p i j dest) s (put u dest (dotProduct x y)) (4+(1+(1+(n*9+2)))+1) ∧
      get u = get s ∧ u.mem = s.mem := by
  apply scalar_spec h dest (by simp only [List.map_cons,List.map_nil]; decide) (fun mem => mem = s.mem)
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr] at setup
  obtain ⟨o,k,b,c,_⟩ := setup
  have := lhs.size
  have := h.room i
  have := h.room j
  obtain ⟨e,run,out,_,same⟩ := Kernel.dot_spec (x := x) (y := y) ⟨o,k.trans len⟩ b c
    (by omega : n < 2^w) (by omega) (by omega)
    (fun j => (congrFun mem _).trans (lhs.data j))
    (fun j => (congrFun mem _).trans (rhs.data j))
  exact ⟨e,run,out,same.trans mem⟩

theorem unchanged (regs : get t = get s) (mem : t.mem = s.mem) (i : Page) : Before a s t i :=
  ⟨regs,fun j _ => congrFun mem j,fun j _ => congrFun mem j⟩

end
end MatrixAlgorithms.Workspace
