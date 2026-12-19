import RealRAM.FlatSampler

namespace RealRAM.Flat
noncomputable section

/-- Count one slot per operand or loop frame. A loop frame reserves both
a remaining fuel register and space for an optional lexical index. -/
def delta : Instr → ℤ
  | .op (.lit _) | .op (.index _) | .op .zero | .op .one => 1
  | .op (.draw _) | .op (.nat _) | .op (.real _) | .op (.leave false) => -1
  | .op (.leave true) => -2
  | .op (.enter true) => 1
  | .op (.testN _) | .op (.testR _) | .op (.saveR _) | .op (.saveN _) => -2
  | _ => 0

def net (x : Text) := (x.map delta).sum
def level (p : Text) (i : ℕ) := net (p.take i)

def jumpOK (p : Text) (i : ℕ) : Instr → Prop
  | .jump n | .cond _ n | .exhausted n => level p (i+1+n) = level p i
  | .back n => level p (i-n) = level p i
  | _ => True

def Marks (p : Text) (i : ℕ) (x : Text) :=
  ∀ j a, x[j]? = some a → jumpOK p (i+j) a

def Safe (x : Text) := ∀ p i, At p i x → Marks p i x

variable {p x y : Text} {i : ℕ} {a : Instr}
@[simp] theorem net_append (x y : Text) : net (x++y) = net x + net y := by simp [net]
@[simp] theorem net_cons (a : Instr) (x : Text) : net (a::x) = delta a + net x := by simp [net]
@[simp] theorem net_nil : net [] = 0 := rfl

theorem Marks.cons (ha : jumpOK p i a) (hx : Marks p (i+1) x) : Marks p i (a::x) := by
  rintro (_|j) b hb
  · simpa using (show jumpOK p i b from (by simp at hb; exact hb ▸ ha))
  · rw [show i+j.succ = i+1+j by omega]
    exact hx _ _ (by simpa using hb)

theorem Marks.append (hx : Marks p i x) (hy : Marks p (i+x.length) y) : Marks p i (x++y) := by
  intro j a hj
  rw [List.getElem?_append] at hj
  split at hj
  · exact hx _ _ hj
  · simpa only [add_assoc,Nat.add_sub_of_le (by omega : x.length ≤ j)] using hy _ _ hj

theorem Safe.append (hx : Safe x) (hy : Safe y) : Safe (x++y) :=
  fun _ _ h => (hx _ _ h.left).append (hy _ _ h.right)

@[simp] theorem safeNil : Safe [] := by intro p i _ j a h; simp at h
@[simp] theorem safeOp (o : Op) : Safe [.op o] :=
  fun p _ h => Marks.cons trivial (safeNil p _ h.tail)

theorem At.nextLevel (h : p[i]? = some a) : level p (i+1) = level p i + delta a := by
  rw [level,List.take_add_one]
  simp [h,level]

theorem At.finish (h : At p i x) : level p (i+x.length) = level p i + net x := by
  induction x generalizing i with
  | nil => simp
  | cons a x ih =>
    rw [List.length_cons,show i+(x.length+1) = (i+1)+x.length by omega,
      ih h.tail,At.nextLevel h.head,net_cons,add_assoc]

def Balanced (x : Text) := Safe x ∧ net x = 0

theorem balancedArms (hx : Balanced x) (hy : Balanced y) : Balanced (arms x y) := by
  refine ⟨?_,by simp [arms,delta,hx.2,hy.2]⟩
  intro p i h
  have e := At.nextLevel h.head
  have f := h.tail.left.finish
  have g := At.nextLevel h.tail.right.head
  have k := h.tail.right.tail.finish
  simp only [hx.2,hy.2,delta,add_zero] at e f g k
  apply Marks.cons
  · simp only [jumpOK]
    rw [← add_assoc,g,f,e]
  apply Marks.append (hx.1 _ _ h.tail.left)
  exact Marks.cons (k.trans g) (hy.1 _ _ h.tail.right.tail)

theorem balancedCycle (c : Bool) (netX : net x = 0)
    (ok : ∀ p i, At p i (x ++ [.op (.advance c),.back (x.length+2),.op (.leave c)]) →
      Marks p i x) : Safe (cycle c x) := by
  intro p i h
  have start := At.nextLevel h.head
  have done := h.tail.left.finish
  have adv := At.nextLevel h.tail.right.head
  have back := At.nextLevel h.tail.right.tail.head
  simp only [netX,delta,add_zero] at start done adv back
  apply Marks.cons
  · simp only [jumpOK]
    rw [show i+1+(x.length+2) = i+1+x.length+1+1 by omega,back,adv,done,start]
  apply Marks.append (ok _ _ h.tail)
  refine Marks.cons trivial ?_
  apply Marks.cons
  · simp only [jumpOK]
    rw [show i+1+x.length+1-(x.length+2) = i by omega,adv,done,start]
  exact safeOp _ _ _ h.tail.right.tail.tail

theorem guardedSafe {g : Text} (hg : Balanced g) (hx : Balanced x) :
    Safe (cycle false (guardBody g x)) := by
  apply balancedCycle false (by simp [guardBody,hg.2,hx.2,delta])
  intro p i h
  apply Marks.append (hg.1 _ _ h.left.left)
  apply Marks.cons _ (hx.1 _ _ h.left.right.tail)
  have e := At.nextLevel h.left.right.head
  have f := h.left.right.tail.finish
  have l := At.nextLevel h.right.head
  have b := At.nextLevel h.right.tail.head
  simp only [guardBody,List.length_append,List.length_cons,delta,hx.2,add_zero] at e f l b
  simp only [jumpOK]
  rw [show i+g.length+1+(x.length+2) = i+(g.length+(x.length+1))+1+1 by omega,
    b,l,show i+(g.length+(x.length+1)) = i+g.length+1+x.length by omega,f,e]

variable {ext : Bool} {d : ℕ}

theorem natSafe (e : NatExpr d ext) : Safe (nat e) ∧ net (nat e) = 1 := by
  induction e <;> simp only [nat] <;> constructor
  all_goals first | (solve | repeat' first | apply Safe.append | exact safeOp _ | exact And.left (by assumption)) | simp_all [delta]

theorem realSafe (e : ScalarExpr d ext) : Safe (real e) ∧ net (real e) = 1 := by
  induction e <;> simp only [real] <;> constructor
  all_goals first | (solve | repeat' first | apply Safe.append | exact safeOp _ | exact (natSafe _).1 | exact And.left (by assumption)) | simp_all [delta,(natSafe _).2]

theorem testSafe (t : Test d ext) : Balanced (test t) := by
  cases t <;> simp only [test] <;> constructor
  all_goals first | (solve | repeat' first | apply Safe.append | exact safeOp _ | exact (natSafe _).1 | exact (realSafe _).1) |
    simp [delta,(natSafe _).2,(realSafe _).2]

theorem Balanced.seq (a : Balanced x) (b : Balanced y) : Balanced (x++y) :=
  ⟨a.1.append b.1,by simp [a.2,b.2]⟩

theorem guardedGood (n : NatExpr d ext) (g : Test d ext) (hx : Balanced x) :
    Balanced (nat n ++ [.op (.enter false)] ++ cycle false (guardBody (test g) x)) := by
  exact ⟨((natSafe n).1.append (safeOp _)).append (guardedSafe (testSafe g) hx),
    by simp [cycle,guardBody,hx.2,(testSafe g).2,(natSafe n).2,delta]⟩

theorem balanced (p : Code ext d) : Balanced (compile p) := by
  induction p with
  | skip => exact ⟨safeNil,rfl⟩
  | block _ h => exact h
  | seq _ _ h g => exact h.seq g
  | branch t _ _ h g => exact (testSafe t).seq (balancedArms h g)
  | store b i x =>
    exact ⟨((natSafe i).1.append (realSafe x).1).append (safeOp _),
      by simp [compile,(natSafe _).2,(realSafe _).2,delta]⟩
  | storeNat b i x =>
    exact ⟨((natSafe i).1.append (natSafe x).1).append (safeOp _),
      by simp [compile,(natSafe _).2,delta]⟩
  | forRange n _ h =>
    exact ⟨((natSafe n).1.append (safeOp _)).append
      (balancedCycle true h.2 (fun _ _ loc => h.1 _ _ loc.left)),
      by simp [compile,cycle,h.2,(natSafe n).2,delta]⟩
  | guardedLoop n g _ h => exact guardedGood n g h

theorem randomBalanced (p : Random.RandomCode ext) : Balanced (random p) := by
  induction p with
  | embed p => exact balanced p
  | seq _ _ h g => exact h.seq g
  | branch t _ _ h g => exact (testSafe t).seq (balancedArms h g)
  | bit b i => exact ⟨(natSafe i).1.append (safeOp _),by simp [random,delta,(natSafe _).2]⟩
  | loop n g _ h => exact guardedGood n g h

def slots (r : Reg) : ℤ := r.ns.length + r.rs.length + (r.fuel.length : ℤ) + r.idx.length

variable {w : ℕ}

theorem effect (m : Store w) (r : Reg) (a : Op) (u : State w)
    (h : perform m r a = some u) : slots u.2 = slots r + delta (.op a) := by
  cases a <;> (try rename_i b; guard_hyp b : Bool; cases b) <;> simp only [perform,pushN,Option.bind_eq_some_iff] at h
  all_goals try obtain ⟨_,_,h⟩ := h
  all_goals
    simp only [slots,delta]
    (repeat' first | split at h | split) <;>
      simp_all only [Option.some.injEq,reduceCtorEq,List.length_cons,Nat.cast_add,Nat.cast_one] <;>
      try subst u
  all_goals (try simp_all) <;> omega

theorem validTransition {s t : State w} {j : ℕ} (h : step p i s = .next j t) :
    ∃ a, p[i]? = some a ∧ transition i s a = some (j,t) := by
  unfold step at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨_,by assumption,by assumption⟩

theorem aligned {s t : State w} {j : ℕ} (g : Safe p) (hs : slots s.2 = level p i)
    (h : step p i s = .next j t) : slots t.2 = level p j := by
  obtain ⟨a,loc,tr⟩ := validTransition h
  have ok := g p 0 (by intro l b hb; rw [zero_add]; exact hb) i a loc
  rw [zero_add] at ok
  have eq := At.nextLevel loc
  cases a with
  | op o =>
    simp only [transition,Option.map_eq_some_iff] at tr
    obtain ⟨u,e,k⟩ := tr
    cases k
    exact (effect _ _ _ _ e).trans (by rw [hs,eq])
  | halt => contradiction
  | jump =>
    cases tr
    exact hs.trans ok.symm
  | back =>
    simp only [transition] at tr
    split at tr <;> try contradiction
    cases tr
    exact hs.trans ok.symm
  | cond =>
    cases tr
    split
    · exact hs.trans ok.symm
    · rw [add_zero,eq]; simp only [delta,add_zero]; exact hs
  | exhausted =>
    simp only [transition] at tr
    split at tr <;> try contradiction
    cases tr
    split
    · exact hs.trans ok.symm
    · rw [add_zero,eq]; simp only [delta,add_zero]; exact hs

theorem pathLevel {s t : State w} {j k : ℕ} (g : Safe p)
    (hs : slots s.2 = level p i) (h : Steps p i s j t k) : slots t.2 = level p j := by
  induction h with
  | refl => exact hs
  | one e => exact aligned g hs e
  | trans _ _ ih jh => exact jh (ih hs)

theorem net_le (x : Text) : net x ≤ x.length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have le : delta a ≤ 1 := by unfold delta; split <;> decide
    rw [net_cons,List.length_cons,Nat.cast_add,Nat.cast_one]; omega

theorem registerBound {m : Store w} {t : State w} {j k : ℕ} (g : Safe p)
    (ω : Random.Tape) (c : ℕ) (h : Steps p 0 (m,start ω c) j t k) :
    slots t.2 ≤ p.length := by
  rw [pathLevel g (by rfl) h]
  exact (net_le _).trans (by simp)

theorem safeHalt (h : Safe x) : Safe (x ++ [.halt]) :=
  h.append (fun p _ loc => Marks.cons trivial (safeNil p _ loc.tail))

theorem safeText (p : Code ext 0) : Safe (text p) := safeHalt (balanced p).1
theorem safeBinary (p : Random.RandomCode ext) : Safe (binary p) := safeHalt (randomBalanced p).1

end
end RealRAM.Flat
