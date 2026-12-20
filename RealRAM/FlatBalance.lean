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

open Cslib.Program (Contains)

def jumpOK (p : Text) (i : ℕ) : Instr → Prop
  | .goto j | .jumpIf _ j => level p j = level p i
  | _ => True

def Marks (p : Text) (i : ℕ) (x : Text) :=
  ∀ j a, x[j]? = some a → jumpOK p (i+j) a

variable {p x y : Text} {i : ℕ} {a : Instr}

theorem Marks.cons (ha : jumpOK p i a) (hx : Marks p (i+1) x) : Marks p i (a::x) := by
  rintro (_|j) b hb
  · simp at hb; subst b; exact ha
  · rw [show i+j.succ = i+1+j by omega]
    exact hx _ _ (by simpa using hb)

theorem Marks.append (hx : Marks p i x) (hy : Marks p (i+x.length) y) : Marks p i (x++y) := by
  intro j a hj
  rw [List.getElem?_append] at hj
  split at hj
  · exact hx _ _ hj
  · simpa only [add_assoc,Nat.add_sub_of_le (by omega : x.length ≤ j)] using hy _ _ hj

theorem nextLevel (h : p[i]? = some a) : level p (i+1) = level p i + delta a := by
  rw [level,List.take_add_one]
  simp [h,level,net]

/-- Check the register effect at each block boundary once. Only blocks
with zero effect can be skipped by a jump or repeated in a loop. -/
def Effect (c : Block) (k : ℤ) :=
  ∀ ⦃p : Text⦄ ⦃i : ℕ⦄, Contains p i (c.assemble (machine 0) i) →
    Marks p i (c.assemble (machine 0) i) ∧ level p (i+c.size) = level p i + k

variable {b c : Block} {j k : ℤ}

private theorem size_eq (b : Block) (i : ℕ) :
    (b.assemble (machine 0) i).length = b.size :=
  Cslib.Program.Code.length_assemble (machine 0) b i

theorem Effect.op (o : Op) : Effect (.op o) (delta (.op o)) := by
  intro p i h
  exact ⟨Marks.cons trivial (by intro _ _ e; simp at e),nextLevel h.head⟩

theorem Effect.seq (a : Effect b j) (d : Effect c k) : Effect (.seq b c) (j+k) := by
  intro p i h
  simp only [Cslib.Program.Code.assemble] at h ⊢
  obtain ⟨hm,he⟩ := a h.append_left
  obtain ⟨hn,hf⟩ := d (by have l := h.append_right; rw [size_eq b i] at l; exact l :
    Contains p (i+b.size) _)
  exact ⟨hm.append (by rw [size_eq b i]; exact hn),
    by rw [Cslib.Program.Code.size,← Nat.add_assoc,hf,he,add_assoc]⟩

theorem Effect.branch (a : Effect b 0) (d : Effect c 0) : Effect (.branch .flag b c) 0 := by
  intro p i h
  simp only [Cslib.Program.Code.assemble,List.cons_append] at h ⊢
  have e := nextLevel h.head
  obtain ⟨hm,hf⟩ := d h.cons_tail.append_left
  have rest := h.cons_tail.append_right
  rw [size_eq c (i+1)] at rest
  have g := nextLevel rest.head
  have shift : i+1+c.size+1 = i+c.size+2 := by omega
  obtain ⟨hn,hk⟩ := a (by have hh := rest.cons_tail; rw [shift] at hh; exact hh :
    Contains p (i+c.size+2) (b.assemble (machine 0) (i+c.size+2)))
  simp only [delta,add_zero] at e hf g hk
  have endPC : i+c.size+b.size+2 = i+c.size+2+b.size := by omega
  refine ⟨Marks.cons ?_ (hm.append ?_),?_⟩
  · change level p (i+c.size+2) = _
    rw [← shift,g,hf,e]
  · rw [size_eq]
    refine Marks.cons ?_ (by rw [shift]; exact hn)
    change level p (i+c.size+b.size+2) = _
    rw [endPC,hk,← shift,g]
  · rw [Cslib.Program.Code.size,show i+(c.size+b.size+2) = i+c.size+2+b.size by omega,
        hk,← shift,g,hf,e,add_zero]

theorem Effect.loop (a : Effect b 0) : Effect (.loopUntil .done b) 0 := by
  intro p i h
  simp only [Cslib.Program.Code.assemble,List.cons_append] at h ⊢
  have e := nextLevel h.head
  obtain ⟨hm,hf⟩ := a h.cons_tail.append_left
  have g := nextLevel h.cons_tail.append_right.head
  rw [size_eq b (i+1)] at g
  simp only [delta,add_zero] at e hf g
  have endPC : level p (i+b.size+2) = level p i := by
    rw [show i+b.size+2 = i+1+b.size+1 by omega,g,hf,e]
  refine ⟨Marks.cons endPC (hm.append ?_),?_⟩
  · rw [size_eq]
    exact Marks.cons (hf.trans e).symm (by intro _ _ h; simp at h)
  · simpa only [Cslib.Program.Code.size,add_assoc,add_zero] using endPC

variable {ext : Bool} {d : ℕ}

theorem natSafe (x : NatExpr d ext) : Effect (nat x) 1 := by
  induction x with
  | lit n => exact Effect.op (.lit n)
  | index i => exact Effect.op (.index i)
  | load b _ h => exact h.seq (Effect.op (.loadN b))
  | add _ _ a b | sub _ _ a b | mul _ _ a b | quot _ _ _ a b | rem _ _ _ a b =>
    simp only [nat]; exact (a.seq b).seq (Effect.op _)

theorem realSafe (x : ScalarExpr d ext) : Effect (real x) 1 := by
  induction x with
  | zero => exact Effect.op .zero
  | one => exact Effect.op .one
  | cast i | load _ i => simp only [real]; exact (natSafe i).seq (Effect.op _)
  | add _ _ a b | sub _ _ a b | mul _ _ a b | div _ _ a b | min _ _ _ a b | max _ _ _ a b =>
    simp only [real]; exact (a.seq b).seq (Effect.op _)

theorem testSafe (t : Test d ext) : Effect (test t) 0 := by
  cases t with
  | lt x y | eq x y => simp only [test]; exact ((natSafe x).seq (natSafe y)).seq (Effect.op _)
  | below x y | equal x y => simp only [test]; exact ((realSafe x).seq (realSafe y)).seq (Effect.op _)

theorem guardedGood (n : NatExpr d ext) (g : Test d ext) (hx : Effect b 0) :
    Effect (.seq (.seq (nat n) (.op (.enter false))) (cycle false (guardBody (test g) b))) 0 :=
  ((natSafe n).seq (Effect.op (.enter false))).seq
    (((testSafe g).seq ((Effect.op .stop).branch (hx.seq (Effect.op (.advance false))))).loop.seq
      (Effect.op (.leave false)))

theorem balanced (p : Code ext d) : Effect (compile p) 0 := by
  induction p with
  | skip => exact fun _ _ _ => ⟨by intro _ _ e; simp [compile,Cslib.Program.Code.assemble] at e,by simp [compile]⟩
  | block _ h => exact h
  | seq _ _ h g => exact h.seq g
  | branch t _ _ h g => exact (testSafe t).seq (((Effect.op .clear).seq h).branch g)
  | store b i x => exact ((natSafe i).seq (realSafe x)).seq (Effect.op (.saveR b))
  | storeNat b i x => exact ((natSafe i).seq (natSafe x)).seq (Effect.op (.saveN b))
  | forRange n _ h =>
    exact ((natSafe n).seq (Effect.op (.enter true))).seq
      ((h.seq (Effect.op (.advance true))).loop.seq (Effect.op (.leave true)))
  | guardedLoop n g _ h => exact guardedGood n g h

theorem randomBalanced (p : Random.RandomCode ext) : Effect (random p) 0 := by
  induction p with
  | embed p => exact balanced p
  | seq _ _ h g => exact h.seq g
  | branch t _ _ h g => exact (testSafe t).seq (((Effect.op .clear).seq h).branch g)
  | bit b i => exact (natSafe i).seq (Effect.op (.draw b))
  | loop n g _ h => exact guardedGood n g h

def Safe (p : Text) := Marks p 0 p

theorem Effect.safe (h : Effect b 0) : Safe (assemble b) := by
  have loc : Contains (assemble b) 0 (b.assemble (machine 0) 0) :=
    ⟨[],[.halt],by simp [assemble],rfl⟩
  exact (h loc).1.append (Marks.cons trivial (by intro _ _ h; simp at h))

theorem safeText (p : Code ext 0) : Safe (text p) := (balanced p).safe
theorem safeBinary (p : Random.RandomCode ext) : Safe (binary p) := (randomBalanced p).safe

def slots (r : Reg) : ℤ := r.ns.length + r.rs.length + (r.fuel.length : ℤ) + r.idx.length

variable {w : ℕ}

theorem effect (m : Store w) (r : Reg) (a : Op) (u : State w)
    (h : perform m r a = some u) : slots u.2 = slots r + delta (.op a) := by
  cases a <;> (try rename_i b; guard_hyp b : Bool; cases b) <;> simp only [perform,pushN,Option.bind_eq_some_iff] at h
  all_goals try obtain ⟨_,_,h⟩ := h
  all_goals
    simp only [slots,delta]
    (repeat' split at h) <;>
      (try simp_all only [Option.some.injEq,reduceCtorEq,List.length_cons,Nat.cast_add,Nat.cast_one]) <;>
      try subst u
  all_goals try simp_all
  all_goals omega

theorem aligned {s t : ℕ × State w} (g : Safe p) (hs : slots s.2.2 = level p s.1)
    (h : nextPC p s = some t) : slots t.2.2 = level p t.1 := by
  cases loc : p[s.1]? with
  | none => simp [nextPC,loc] at h
  | some a =>
    have ok := g _ _ loc
    rw [zero_add] at ok
    have eq := nextLevel loc
    cases a with
    | halt => simp [nextPC,loc] at h
    | op o =>
      cases e : perform s.2.1 s.2.2 o <;> simp [nextPC,loc,e] at h
      subst t
      exact (effect _ _ _ _ e).trans (by rw [hs,eq])
    | goto =>
      simp [nextPC,loc] at h
      subst t
      exact hs.trans ok.symm
    | jumpIf c j =>
      simp [nextPC,loc] at h
      subst t
      dsimp only
      split
      · exact hs.trans ok.symm
      · simpa [eq,delta] using hs

theorem pathLevel {s t : ℕ × State w} {k : ℕ} (g : Safe p)
    (hs : slots s.2.2 = level p s.1) (h : Steps p s t k) : slots t.2.2 = level p t.1 := by
  induction h with
  | refl => exact hs
  | tail _ _ _ _ e ih => exact aligned g ih e

theorem net_le (x : Text) : net x ≤ x.length := by
  induction x with
  | nil => simp [net]
  | cons a x ih =>
    have le : delta a ≤ 1 := by unfold delta; split <;> decide
    simp only [net,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢; omega

theorem registerBound {m : Store w} {t : State w} {j k : ℕ} (g : Safe p)
    (ω : Random.Tape) (c : ℕ) (h : Steps p (0,m,start ω c) (j,t) k) :
    slots t.2 ≤ p.length := by
  exact (pathLevel g (by rfl) h).le.trans (by
    unfold level
    exact (net_le _).trans (by simp))

end
end RealRAM.Flat
