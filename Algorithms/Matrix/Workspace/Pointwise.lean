import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Workspace.Memory

/-! Pointwise passes with two scalar parameters. Inputs may be updated in place. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def zip (p q r : Slot) (i j k : Page) (op : Block) : Program :=
  invokeWith [(1,33),(2,p),(6,slot i),(5,slot j),(4,slot k),(7,q),(12,r)]
    (update (.seq (pair 6) op))

def PairOp (op : Block) (c d : ℕ ⊕ ℝ) (f : ℝ → ℝ → ℝ) (b : ℕ) :=
  readOnly op ∧ ∀ {w} (s : D) (x y : ℝ),
    s.regs 7 = c → s.regs 12 = d → s.regs 8 = .inr x → s.regs 9 = .inr y →
    ∃ t, Exec w op s t b ∧ t.regs 8 = .inr (f x y) ∧ Frame {8,10} ∅ s t

theorem zip_spec {op : Block} {c d : ℕ ⊕ ℝ} {f : ℝ → ℝ → ℝ} {v : Vec n}
    (opOk : PairOp op c d f b)
    (h : Ready w a s) (len : get s p = .inl n)
    (lhs : Stored a s i x) (rhs : Stored a s j y)
    (C : get s q = c) (D' : get s r = d)
    (eq : (fun i => f (x i) (y i)) = v) :
    ∃ t, ExecWithin w (zip p q r i j k op) s t (10+n*(b+9)) ∧
      Stored a t k v ∧ Changed a s t k := by
  subst v
  rw [show 10+n*(b+9) = 7+(1+(n*(4+b+3+2)+2)) by
    rw [show 4+b+3+2 = b+9 by omega]; omega]
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) lhs.size
  intro u mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr] at setup
  obtain ⟨one,num,left,right,dest,first,second,_⟩ := setup
  have := h.room i
  have := h.room j
  have := h.room k
  have := lhs.size
  have safe (z : Page) : base a z+n ≤ base a k ∨ base a k ≤ base a z := by
    rcases lt_or_ge z k with lt|ge
    · exact .inl ((Nat.add_le_add_left this.le _).trans (apart a lt))
    exact .inr (Nat.add_le_add_left (Nat.mul_le_mul_right _ ge) _)
  obtain ⟨e,run,_,out,_,rest⟩ := zipWith_spec (w := w) (x := x) (y := y) (f := f) (b := b)
    opOk.1 (fun l u v keep => opOk.2 l u v ((keep 7 (by decide)).trans (first.trans C))
      ((keep 12 (by decide)).trans (second.trans D')))
    ⟨one,num.trans len⟩ left right dest (by decide) (by omega) (by omega) (by omega) (by omega)
    (safe i) (safe j) (fun z => (congrFun mem _).trans (lhs.data z))
    (fun z => (congrFun mem _).trans (rhs.data z))
  exact ⟨e,run.within,out,rest⟩

theorem PairOp.of_binary {op : Block} {f : ℝ → ℝ → ℝ} (h : Binary op f b) (c d : ℕ ⊕ ℝ) :
    PairOp op c d f b :=
  ⟨h.1,fun {w} s x y _ _ => h.2 w s x y⟩


def multiplyGain : Block :=
  .seq (.op (.alu .mul 10 ![7,9])) <| .seq (.op (.alu .add 10 ![12,10])) (.op (.alu .mul 8 ![8,10]))

theorem multiplyGain_spec (η : ℝ) :
    PairOp multiplyGain (.inr η) (.inr 1) (fun x y => x*(1+η*y)) 3 := by
  refine ⟨by decide,?_⟩
  intro w s x y rate one left right
  have run : Exec w multiplyGain s _ 3 :=
    thenDo 2 (exec_mul rate right) <| thenDo 1 (exec_add (x := 1) (y := η*y) (by exact one) rfl)
      (exec_mul (x := x) (y := 1+η*y) (by exact left) rfl)
  exact ⟨_,run,rfl,Frame.scratch run.within _ (by decide)⟩

def average : Block :=
  .seq (.op (.alu .mul 8 ![7,8])) <| .seq (.op (.alu .add 8 ![8,9])) <|
  .seq (.op (.alu .add 10 ![7,12])) (.op (.alu .div 8 ![8,10]))

theorem average_spec (i : ℕ) :
    PairOp average (.inr i) (.inr 1) (fun x y => (i*x+y)/(i+1)) 4 := by
  refine ⟨by decide,?_⟩
  intro w s x y count one left right
  have run : Exec w average s _ 4 :=
    thenDo 3 (exec_mul count left) <| thenDo 2 (exec_add (x := i*x) (y := y) rfl (by exact right)) <|
    thenDo 1 (exec_add (x := (i : ℝ)) (y := 1) (by exact count) (by exact one))
      (exec_div (x := i*x+y) (y := i+1) (by rfl) rfl (by positivity))
  exact ⟨_,run,rfl,Frame.scratch run.within _ (by decide)⟩

def flipBelow : Block :=
  .seq (.op (.alu .neg 10 ![8])) (replaceIf (.test .lt ![9,7]) 8 10)

theorem flipBelow_spec (v : ℝ) (d : ℕ ⊕ ℝ) :
    PairOp flipBelow (.inr v) d (fun x y => if y < v then -x else x) 3 := by
  refine ⟨by decide,?_⟩
  intro w s x y bound _ left right
  let e := s.set 10 (.inr (-x))
  have test := lt_eval w (show e.regs 9 = .inr y from right) (show e.regs 7 = .inr v from bound)
  obtain ⟨t,move,res,_⟩ := replaceIf_spec (show e.regs 8 = .inr x from left)
    (show e.regs 10 = .inr (-x) from rfl) test
  have run : Exec w flipBelow s t 3 := (exec_neg left).seq move
  exact ⟨_,run,res,Frame.scratch run.within _ (by decide)⟩

end
end MatrixAlgorithms.Workspace
