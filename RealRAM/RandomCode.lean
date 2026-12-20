import RealRAM.RandomTree

namespace RealRAM.Random
noncomputable section

abbrev Outcome := Result Memory
abbrev Law := Tree Outcome

def charge (u : Usage) (t : Law) : Law :=
  t.bind fun r => .leaf ⟨r.value,u.append r.usage⟩

def chain (t : Law) (next : Memory → Law) : Law :=
  t.bind fun r => charge r.usage (next r.value)

def repeatUntil (test : Memory → Result Bool) (body : Memory → Law) : ℕ → Memory → Law
  | 0,s => .leaf ⟨s,0,0⟩
  | k+1,s =>
    let g := test s
    let fee := g.usage.append ⟨1,0⟩
    if g.value then .leaf ⟨s,fee⟩
    else charge fee (chain (body s) fun t => charge ⟨2,0⟩ (repeatUntil test body k t))

inductive RandomCode (ext : Bool := false) where
  | embed (p : Code ext 0)
  | bit (b : ℕ) (i : NatExpr 0 ext)
  | seq (p q : RandomCode ext)
  | branch (test : Test 0 ext) (p q : RandomCode ext)
  | loop (fuel : NatExpr 0 ext) (stop : Test 0 ext) (p : RandomCode ext)

variable {ext : Bool}
namespace RandomCode

def law : RandomCode ext → Memory → Law
  | .embed p,s => .leaf (run p emptyEnv s)
  | .bit b i,s =>
    let dst := i.eval emptyEnv s
    let endAt := fun v => Tree.leaf (α := Outcome)
      ⟨s.writeNat b dst.value v,dst.usage.append ⟨2,max b v⟩⟩
    .fork (endAt 0) (endAt 1)
  | .seq p q,s => chain (p.law s) q.law
  | .branch t p q,s =>
    let g := t.eval emptyEnv s
    charge (g.usage.append ⟨1,0⟩) (if g.value then p.law s else q.law s)
  | .loop n t p,s =>
    let f := n.eval emptyEnv s
    charge (f.usage.append ⟨1,0⟩) (repeatUntil (t.eval emptyEnv) p.law f.value s)

structure Run where
  result : Outcome
  bits : ℕ
  cursor : ℕ

def execute (p : RandomCode ext) (s : Memory) (ω : Tape) (i : ℕ) : Run :=
  let r := (p.law s).walk ω i
  ⟨r.1,r.2,i+r.2⟩

theorem embed_eq (p : Code ext 0) (s : Memory) (ω : Tape) (i : ℕ) :
    (embed p).execute s ω i = ⟨run p emptyEnv s,0,i⟩ := rfl

theorem draw (b : ℕ) (a : NatExpr 0 ext) (s : Memory) (ω : Tape) (i : ℕ) :
    (bit b a).execute s ω i =
      ⟨⟨s.writeNat b (a.read emptyEnv s) (ω i).toNat,a.cost+2,
        max (a.peak emptyEnv s) (max b (ω i).toNat)⟩,1,i+1⟩ := by
  cases h : ω i <;> simp [execute,law,Tree.walk,h,NatExpr.eval,Usage.append]

theorem advance (p : RandomCode ext) (s : Memory) (ω : Tape) (i : ℕ) :
    (p.execute s ω i).cursor = i + (p.execute s ω i).bits := rfl

theorem prefix_eq (p : RandomCode ext) (s : Memory) (ω ν : Tape) (i : ℕ)
    (h : ∀ j < (p.execute s ω i).bits, ω (i+j) = ν (i+j)) :
    p.execute s ω i = p.execute s ν i := by
  unfold execute
  rw [(p.law s).prefix_eq ω ν i h]

theorem seq_eq (p q : RandomCode ext) (s : Memory) (ω : Tape) (i : ℕ) :
    (p.seq q).execute s ω i =
      let a := p.execute s ω i
      let b := q.execute a.result.value ω a.cursor
      ⟨⟨b.result.value,a.result.usage.append b.result.usage⟩,a.bits+b.bits,b.cursor⟩ := by
  simp only [execute,law,chain,charge,Tree.walk_bind,Tree.walk,add_zero,add_assoc]

theorem bind (p q : RandomCode ext) (s : Memory) (f : Outcome → ℕ → ℝ) :
    ((p.seq q).law s).expect f =
      (p.law s).expect (fun a i => (q.law a.value).expect
        (fun b j => f ⟨b.value,a.usage.append b.usage⟩ (i+j))) := by
  simp only [law,chain,charge,Tree.expectation_bind,Tree.expect,add_zero]

end RandomCode

theorem charge_walk (u : Usage) (t : Law) (ω : Tape) (i : ℕ) :
    (charge u t).walk ω i =
      (⟨(t.walk ω i).1.value,u.append (t.walk ω i).1.usage⟩,(t.walk ω i).2) := by
  simp [charge,Tree.walk_bind,Tree.walk]

theorem chain_walk (t : Law) (next : Memory → Law) (ω : Tape) (i : ℕ) :
    (chain t next).walk ω i =
      let a := t.walk ω i
      let b := (next a.1.value).walk ω (i+a.2)
      (⟨b.1.value,a.1.usage.append b.1.usage⟩,a.2+b.2) := by
  simp only [chain,Tree.walk_bind,charge_walk]

theorem charge_pay (u : Usage) (t : Law) (f : Outcome → ℕ → ℝ) :
    (charge u t).expect f = t.expect (fun a i => f ⟨a.value,u.append a.usage⟩ i) := by
  simp only [charge,Tree.expectation_bind,Tree.expect,add_zero]

end
end RealRAM.Random
