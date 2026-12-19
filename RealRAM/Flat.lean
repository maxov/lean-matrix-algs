import RealRAM.Complexity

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

inductive Instr where
  | op (a : Op)
  | jump (skip : ℕ)
  | cond (expected : Bool) (skip : ℕ)
  | exhausted (skip : ℕ)
  | back (distance : ℕ)
  | halt

def pushN (m : Store w) (r : Reg) (x : ℕ) : Option (State w) :=
  if x < 2^w then some (m,{r with ns := x::r.ns}) else none

def perform (m : Store w) (r : Reg) : Op → Option (State w)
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

abbrev Text := List Instr
def transition (pc : ℕ) (s : State w) : Instr → Option (ℕ × State w)
  | .op a => (perform s.1 s.2 a).map (pc+1,·)
  | .jump n => some (pc+1+n,s)
  | .cond b n => some (pc+1+(if s.2.flag = b then n else 0),
      (s.1,{s.2 with flag := false}))
  | .exhausted n => match s.2.fuel with
    | k::_ => some (pc+1+(if k = 0 then n else 0),s)
    | _ => none
  | .back n => if n ≤ pc then some (pc-n,s) else none
  | .halt => none

inductive Status (w : ℕ) where
  | fault
  | halted (s : State w)
  | next (pc : ℕ) (s : State w)

def step (p : Text) (pc : ℕ) (s : State w) : Status w :=
  if pc < 2^w then match p[pc]? with
    | none => .fault
    | some .halt => .halted s
    | some a => match transition pc s a with
      | none => .fault
      | some (j,t) => if j < 2^w then .next j t else .fault
  else .fault

/-- A path counts unit-cost instructions. The exit PC is not executed. -/
inductive Steps (p : Text) : ℕ → State w → ℕ → State w → ℕ → Prop where
  | refl (i s) : Steps p i s i s 0
  | one {i s j t} : step p i s = .next j t → Steps p i s j t 1
  | trans {i s j t k u a b} : Steps p i s j t a → Steps p j t k u b → Steps p i s k u (a+b)

def At (p : Text) (i : ℕ) (code : Text) :=
  ∀ j a, code[j]? = some a → p[i+j]? = some a

variable {p x y : Text} {i : ℕ}

theorem At.left (h : At p i (x ++ y)) : At p i x := by
  intro j a hj
  exact h j a (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).choose]; exact hj)

theorem At.right (h : At p i (x ++ y)) : At p (i+x.length) y := by
  intro j a hj
  rw [add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact hj

theorem At.head {a : Instr} (h : At p i (a::x)) : p[i]? = some a := h 0 a rfl

theorem At.tail {a : Instr} (h : At p i (a::x)) : At p (i+1) x := by
  intro j b hj
  rw [add_assoc,add_comm 1]
  exact h _ _ (by simpa using hj)

theorem At.bound (h : At p i x) (le : i ≤ p.length) : i+x.length ≤ p.length := by
  cases x with
  | nil => exact le
  | cons a x =>
    have hx := h x.length ((a::x)[x.length]'(by simp)) (List.getElem?_eq_getElem (by simp))
    have := (List.getElem?_eq_some_iff.mp hx).choose
    simp only [List.length_cons]; omega

def Within (p : Text) (i : ℕ) (s : State w) (j : ℕ) (t : State w) (k : ℕ) :=
  ∃ n ≤ k, Steps p i s j t n

variable {s t u : State w} {j k a b : ℕ}
theorem Within.trans (h : Within p i s j t a) (g : Within p j t k u b) :
    Within p i s k u (a+b) := by
  obtain ⟨_,ha,f⟩ := h
  obtain ⟨_,hb,g⟩ := g
  exact ⟨_,Nat.add_le_add ha hb,f.trans g⟩

theorem Within.mono (h : Within p i s j t a) (g : a ≤ b) : Within p i s j t b :=
  let ⟨n,le,d⟩ := h; ⟨n,le.trans g,d⟩

theorem single {z : Instr} (hp : p.length < 2^w) (atPC : p[i]? = some z)
    (le : j ≤ p.length) (h : transition i s z = some (j,t)) :
    Within p i s j t 1 := by
  have hi := ((List.getElem?_eq_some_iff.mp atPC).choose).trans hp
  have hj := le.trans_lt hp
  refine ⟨1,le_rfl,.one ?_⟩
  unfold step
  rw [if_pos hi,atPC]
  cases z <;> simp only [h,if_pos hj]
  cases h

def Fragment (code : Text) (s t : State w) (k : ℕ) :=
  ∀ p i, p.length < 2^w → i ≤ p.length → At p i code → Within p i s (i+code.length) t k

theorem Fragment.seq (h : Fragment x s t a) (g : Fragment y t u b) :
    Fragment (x++y) s u (a+b) := by
  intro p i hp hi hxy
  rw [List.length_append,← add_assoc]
  exact (h p i hp hi hxy.left).trans (g p _ hp (hxy.left.bound hi) hxy.right)

theorem Fragment.mono (h : Fragment x s t a) (g : a ≤ b) : Fragment x s t b :=
  fun p i hp hi hx => (h p i hp hi hx).mono g

theorem primitive (o : Op) (h : perform s.1 s.2 o = some t) :
    Fragment [.op o] s t 1 := by
  intro p i hp hi hx
  exact single hp hx.head (hx.bound hi) (by simp [transition,h])

end
end RealRAM.Flat
