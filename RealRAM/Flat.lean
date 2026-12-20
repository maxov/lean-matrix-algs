import RealRAM.Complexity
import CslibFrontier.Computability.Program.Assemble

namespace RealRAM.Flat
noncomputable section

/-- A bank and an offset are separate checked words. No address product
or allocation proportional to an unbounded source memory is needed. -/
abbrev Addr (w : ℕ) := Fin (2^w) × Fin (2^w)
structure Store (w : ℕ) where
  nat : Addr w → Fin (2^w)
  scalar : Addr w → ℝ

variable {w : ℕ}

def pack (w : ℕ) (s : Memory) : Store w :=
  ⟨fun a => ⟨s.nat a.1 a.2 % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,fun a => s.scalar a.1 a.2⟩

def Store.putN (m : Store w) (a : Addr w) (x : Fin (2^w)) : Store w :=
  {m with nat := Function.update m.nat a x}
def Store.putR (m : Store w) (a : Addr w) (x : ℝ) : Store w :=
  {m with scalar := Function.update m.scalar a x}

theorem putN (s : Memory) (a : Addr w) (x : Fin (2^w)) :
    (pack w s).putN a x = pack w (s.writeNat a.1 a.2 x) := by
  simp only [Store.putN,pack,Memory.writeNat,Store.mk.injEq,and_true]
  funext b
  apply Fin.ext
  by_cases h : b.1 = a.1
  · by_cases g : b.2 = a.2
    · have e := Prod.ext h g
      subst b
      simp [Nat.mod_eq_of_lt x.isLt]
    simp [h,show b ≠ a from fun e => g (congrArg Prod.snd e),mt Fin.ext g]
  simp [show b ≠ a from fun e => h (congrArg Prod.fst e),mt Fin.ext h]

theorem putR (s : Memory) (a : Addr w) (x : ℝ) :
    (pack w s).putR a x = pack w (s.write a.1 a.2 x) := by
  simp only [Store.putR,pack,Memory.write,Store.mk.injEq,true_and]
  funext b
  by_cases h : b.1 = a.1
  · by_cases g : b.2 = a.2
    · have e := Prod.ext h g
      subst b
      simp
    simp [h,show b ≠ a from fun e => g (congrArg Prod.snd e),mt Fin.ext g]
  simp [show b ≠ a from fun e => h (congrArg Prod.fst e),mt Fin.ext h]

inductive NOp where | add | sub | mul | quot | rem
inductive ROp where | add | sub | mul | div | min | max

def NOp.eval : NOp → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .quot => (· / ·)
  | .rem => (· % ·)

def ROp.eval : ROp → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .min => Min.min
  | .max => Max.max

/-- Operand registers and the lexical stacks are distinct. The condition
flag is transient and is consumed by a conditional jump. -/
structure Reg where
  ns : List ℕ := []
  rs : List ℝ := []
  idx : List ℕ := []
  fuel : List ℕ := []
  flag : Bool := false
  -- External accounting, inaccessible as addressable RAM registers.
  tape : ℕ → Bool := fun _ => false
  cursor : ℕ := 0

abbrev State (w : ℕ) := Store w × Reg

inductive Op where
  | draw (b : ℕ)
  | lit (n : ℕ) | index (j : ℕ) | zero | one | cast
  | loadN (b : ℕ) | loadR (b : ℕ) | saveN (b : ℕ) | saveR (b : ℕ)
  | nat (f : NOp) | real (f : ROp)
  | testN (lt : Bool) | testR (lt : Bool)
  | enter (counted : Bool) | leave (counted : Bool) | advance (counted : Bool)

  | clear | stop

def pushN (m : Store w) (r : Reg) (x : ℕ) : Option (State w) :=
  if x < 2^w then some (m,{r with ns := x::r.ns}) else none

def perform (m : Store w) (r : Reg) : Op → Option (State w)
  | .clear => some (m,{r with flag := false})
  | .stop => match r.fuel with
    | _::fs => some (m,{r with flag := false, fuel := 0::fs})
    | [] => none
  | .draw b => match r.ns with
    | i::xs =>
      let v := (r.tape r.cursor).toNat
      if hb : b < 2^w then if hi : i < 2^w then if hv : v < 2^w then
        some (m.putN (⟨b,hb⟩,⟨i,hi⟩) ⟨v,hv⟩,{r with ns := xs,cursor := r.cursor+1})
        else none else none else none
    | _ => none
  | .lit n => pushN m r n
  | .index j => r.idx[j]?.bind (pushN m r)
  | .zero => some (m,{r with rs := 0::r.rs})
  | .one => some (m,{r with rs := 1::r.rs})
  | .cast => match r.ns with
    | x::xs => some (m,{r with ns := xs,rs := (x:ℝ)::r.rs})
    | _ => none
  | .nat f => match r.ns with
    | y::x::xs => pushN m {r with ns := xs} (f.eval x y)
    | _ => none
  | .real f => match r.rs with
    | y::x::xs => some (m,{r with rs := f.eval x y::xs})
    | _ => none
  | .testN lt => match r.ns with
    | y::x::xs => some (m,{r with ns := xs,flag := if lt then decide (x < y) else decide (x = y)})
    | _ => none
  | .testR lt => match r.rs with
    | y::x::xs => some (m,{r with rs := xs,flag := if lt then decide (x < y) else decide (x = y)})
    | _ => none
  | .loadN b => match r.ns with
    | i::xs => if hb : b < 2^w then if hi : i < 2^w then
        some (m,{r with ns := (m.nat (⟨b,hb⟩,⟨i,hi⟩)).val::xs}) else none else none
    | _ => none
  | .loadR b => match r.ns with
    | i::xs => if hb : b < 2^w then if hi : i < 2^w then
        some (m,{r with ns := xs,rs := m.scalar (⟨b,hb⟩,⟨i,hi⟩)::r.rs}) else none else none
    | _ => none
  | .saveN b => match r.ns with
    | x::i::xs => if hb : b < 2^w then if hi : i < 2^w then if hx : x < 2^w then
        some (m.putN (⟨b,hb⟩,⟨i,hi⟩) ⟨x,hx⟩,{r with ns := xs}) else none else none else none
    | _ => none
  | .saveR b => match r.ns,r.rs with
    | i::xs,x::ys => if hb : b < 2^w then if hi : i < 2^w then
        some (m.putR (⟨b,hb⟩,⟨i,hi⟩) x,{r with ns := xs,rs := ys}) else none else none
    | _,_ => none
  | .enter c => match r.ns with
    | n::xs => some (m,{r with ns := xs,fuel := n::r.fuel,idx := if c then 0::r.idx else r.idx})
    | _ => none
  | .leave c => match r.fuel with
    | _::fs =>
      if c then match r.idx with
        | _::js => some (m,{r with fuel := fs,idx := js})
        | _ => none
      else some (m,{r with fuel := fs})
    | _ => none
  | .advance c => match r.fuel with
    | (n+1)::fs =>
      if c then match r.idx with
        | j::js => if j+1 < 2^w then some (m,{r with fuel := n::fs,idx := (j+1)::js}) else none
        | _ => none
      else some (m,{r with fuel := n::fs})
    | _ => none

/- The bank and tape operations are specific to this instruction set.
Sequencing, branches, loops, their costs and assembly come from CSLib. -/
inductive Check where | flag | done

def check (r : Reg) : Check → Bool
  | .flag => r.flag
  | .done => r.fuel.head? == some 0

abbrev isa (w : ℕ) : Cslib.Program.InstructionSet where
  Data := State w
  Op := Op
  Test := Check
  eval a s := perform s.1 s.2 a
  Holds t s := check s.2 t = true
  Rejects t s := check s.2 t = false
  rejects_not_holds := by intro _ _ h g; simp_all

abbrev Block := Cslib.Program.Code Op Check
abbrev Fragment (c : Block) (s t : State w) (k : ℕ) :=
  Cslib.Program.ExecWithin (isa w) c s t k

theorem primitive {s t : State w} (o : Op) (h : perform s.1 s.2 o = some t) :
    Fragment (.op o) s t 1 := Cslib.Program.ExecWithin.op h

inductive Instr where
  | op (a : Op)
  | goto (pc : ℕ)
  | jumpIf (t : Check) (pc : ℕ)
  | halt

abbrev Text := List Instr

def nextPC (p : Text) (s : ℕ × State w) : Option (ℕ × State w) := do
  match ← p[s.1]? with
  | .op a => return (s.1+1, ← perform s.2.1 s.2.2 a)
  | .goto j => return (j,s.2)
  | .jumpIf t j => return (if check s.2.2 t then j else s.1+1,s.2)
  | .halt => none

abbrev machine (w : ℕ) : Cslib.Program.FlatMachine (isa w) where
  Instr := Instr
  op := Instr.op
  goto := Instr.goto
  jumpIf := Instr.jumpIf
  Step p s t := nextPC p s = some t
  step_op := by
    intro p pc a x y h e
    change perform x.1 x.2 a = some y at e
    simp [nextPC,h,e]
  step_goto := by intro p pc j x h; simp [nextPC,h]
  step_jumpIf_pos := by
    intro p pc j t x h e
    change check x.2 t = true at e
    simp [nextPC,h,e]
  step_jumpIf_neg := by
    intro p pc j t x h e
    change check x.2 t = false at e
    simp [nextPC,h,e]

/-- Assembly does not inspect the width. Only the evaluator checks operands. -/
def assemble (c : Block) : Text := c.assemble (machine 0) 0 ++ [.halt]

abbrev Steps (p : Text) (s t : ℕ × State w) := Relation.RelatesInSteps ((machine w).Step p) s t

theorem assembled {c : Block} {s t : State w} {k : ℕ} (h : Fragment c s t k) :
    ∃ n ≤ k, Steps (assemble c) (0,s) (c.size,t) n ∧
      (assemble c)[c.size]? = some .halt := by
  obtain ⟨n,hn,he⟩ := h
  refine ⟨n, hn, ?_, ?_⟩
  · have run := he.runs (machine w) [] [.halt]
    have same (pc : ℕ) : c.assemble (machine w) pc = c.assemble (machine 0) pc := by
      clear run he hn
      induction c generalizing pc <;> simp_all [Cslib.Program.Code.assemble]
    simpa only [List.length_nil, List.nil_append, zero_add, same, assemble] using run
  · have hl := Cslib.Program.Code.length_assemble (machine 0) c 0
    rw [assemble,List.getElem?_append_right hl.le,hl,Nat.sub_self]; rfl

end
end RealRAM.Flat
