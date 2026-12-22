module

public import Algorithms.Machine.RAM.Realization
public import Algorithms.Machine.Memory.Frame
public import CslibFrontier.Computability.Program.Map
public import Mathlib.Logic.Function.Basic

/-! Injective register renaming for GenericRAM. As in Frontier's
WordRAM.Call, a subroutine uses the caller's actual memory. The proof
uses Program.Exec.map with both successful and rejecting tests. -/
@[expose] public section
namespace RAMLib.Registers
open Cslib.GenericRAM

variable {r s n : ℕ} {M : Model} {k : M.Config} (f : Fin r ↪ Fin s)

def op : Op M r → Op M s
  | .const d c => .const (f d) c
  | .copy d a => .copy (f d) (f a)
  | .alu o d args => .alu o (f d) (f ∘ args)
  | .load d a => .load (f d) (f a)
  | .store a b => .store (f a) (f b)

def test : Cond M r → Cond M s
  | .test t args => .test t (f ∘ args)

def rename (c : Code M r) : Code M s := c.map (op f) (test f)

@[simp] theorem size (c : Code M r) : (rename f c).size = c.size :=
  Cslib.Program.Code.size_map _ _ _

def view (x : Data M s) : Data M r := ⟨x.regs ∘ f,x.mem⟩

noncomputable def merge (x : Data M s) (y : Data M r) : Data M s :=
  ⟨Function.extend f y.regs x.regs,y.mem⟩

@[simp] theorem read (x : Data M s) (y : Data M r) (i : Fin r) :
    (merge f x y).regs (f i) = y.regs i :=
  f.injective.extend_apply _ _ _

theorem other (x : Data M s) (y : Data M r) (i : Fin s) (hi : ∀ j, f j ≠ i) :
    (merge f x y).regs i = x.regs i :=
  Function.extend_apply' _ _ _ (by rintro ⟨j,hj⟩; exact hi j hj)

@[simp] theorem view_merge (x : Data M s) (y : Data M r) : view f (merge f x y) = y := by
  have h : (merge f x y).regs ∘ f = y.regs := funext (read f x y)
  rw [view,h]
  rfl

@[simp] theorem merge_view (x : Data M s) : merge f x (view f x) = x := by
  have h : (merge f x (view f x)).regs = x.regs := by
    funext i
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hi
      exact read f _ _ _
    exact other f _ _ i (not_exists.mp hi)
  exact congrArg (fun g => Data.mk g x.mem) h

theorem set (x : Data M s) (y : Data M r) (i : Fin r) (v : M.Value) :
    (merge f x y).set (f i) v = merge f x (y.set i v) := by
  apply congrArg (fun g => Data.mk g y.mem)
  funext l
  by_cases h : ∃ j, f j = l
  · obtain ⟨j,rfl⟩ := h
    by_cases e : j = i
    · subst j
      simp [Data.set,merge,f.injective.extend_apply]
    · change Function.update (merge f x y).regs (f i) v (f j) = (merge f x (y.set i v)).regs (f j)
      rw [Function.update_of_ne (f.injective.ne e),read,read]
      exact (Function.update_of_ne e _ _).symm
  · have a := not_exists.mp h
    change Function.update (merge f x y).regs (f i) v l = (merge f x (y.set i v)).regs l
    rw [Function.update_of_ne (Ne.symm (a i)),other f x y l a,other f x _ l a]

theorem op_eval (o : Op M r) (x : Data M s) (y : Data M r) :
    (op f o).eval k (merge f x y) = (o.eval k y).map (merge f x) := by
  have args {a : ℕ} (u : Fin a → Fin r) :
      (merge f x y).regs ∘ (f ∘ u) = y.regs ∘ u := funext fun i => read f x y (u i)
  have mem : (merge f x y).mem = y.mem := rfl
  cases o with
  | const d c => simp only [op,Op.eval,Data.put,set]; cases M.constant k c <;>
    first | rfl | simp only [Option.bind_some]; split <;> rfl
  | copy => simp only [op,Op.eval,read,Data.move,set]; split <;> rfl
  | alu o d u => simp only [op,Op.eval,args,Data.put,set]; cases M.evalOp k o (y.regs ∘ u) <;>
    first | rfl | simp only [Option.bind_some]; split <;> rfl
  | load d a => simp only [op,Op.eval,read,mem,Data.move,set]; cases M.address k (y.regs a) <;>
    first | rfl | simp only [Option.bind_some]; split <;> rfl
  | store a b => simp only [op,Op.eval,read]; cases M.address k (y.regs a) <;>
    first | rfl | simp only [Option.bind_some]; split <;> rfl

theorem test_eval (t : Cond M r) (x : Data M s) (y : Data M r) :
    (test f t).eval k (merge f x y) = t.eval k y := by
  cases t with
  | test o inputs =>
    exact congrArg (M.evalTest k o) (funext fun i => read f x y (inputs i))

variable {c : Code M r} {x : Data M s} {y : Data M r}

theorem exec (h : Exec k c (view f x) y n) :
    Exec k (rename f c) x (merge f x y) n := by
  have op_ok (o : Op M r) (a b : Data M r) (e : o.eval k a = some b) :
      (op f o).eval k (merge f x a) = some (merge f x b) := by rw [op_eval,e]; rfl
  simpa only [rename,merge_view] using Cslib.Program.Exec.map
    (J := instructionSet (M := M) k s) (op := op f) (test := test f) (state := merge f x)
    op_ok (fun t a => by change _ = some true ↔ _ = some true; rw [test_eval]) h
    (fun _ t a => by change _ = some false → _ = some false; rw [test_eval]; exact id)

theorem within (h : ExecWithin k c (view f x) y n) :
    ExecWithin k (rename f c) x (merge f x y) n :=
  let ⟨t,le,run⟩ := h
  ⟨t,le,exec f run⟩

theorem call {P : Data M r → Prop} (h : ∃ a, ExecWithin k c (view f x) a n ∧ P a) :
    ∃ b, ExecWithin k (rename f c) x b n ∧ P (view f b) ∧
      ∀ i, (∀ j, f j ≠ i) → b.regs i = x.regs i := by
  obtain ⟨a,run,post⟩ := h
  exact ⟨_,within f run,by rwa [view_merge],other f x a⟩

def onRegs {α : Type*} (A : Rep M r α) : Rep M s α :=
  fun k a x => A k a (view f x)

theorem realizes {α β : Type*} {A : Rep M r α} {B : Rep M r β} {g : α → β} {T : α → ℕ}
    {R : Set (Fin r)} {W : Set M.Address} (h : Realizes c A B g T (Frame R W)) :
    Realizes (rename f c) (onRegs f A) (onRegs f B) g T (Frame (f '' R) W) := by
  intro k a x hx
  obtain ⟨b,run,post,keep⟩ := h k a (view f x) hx
  refine ⟨_,within f run,by rw [onRegs,view_merge]; exact post,?_,keep.mem⟩
  intro i hi
  by_cases e : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := e
    rw [read]
    exact keep.reg j (fun hj => hi ⟨j,hj,rfl⟩)
  · exact other f x b i (not_exists.mp e)

end RAMLib.Registers
