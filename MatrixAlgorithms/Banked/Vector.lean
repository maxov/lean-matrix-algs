import RealRAM.Kernels

namespace RealRAM
noncomputable section
variable {depth : ℕ} {ext : Bool}

variable {s t : Memory} {a b : BankId} {n : ℕ}

/-- Sequential composition with the intermediate state available to the proof.
The continuation is a proof, not runtime code selection. -/
theorem Hoare.bind {p q : Code ext depth} {P Q R : Assertion} {c d : ℕ} {e : Env depth}
    (h : Hoare p P Q c e) (next : ∀ u, Q u → Hoare q (· = u) R d e) :
    Hoare (p ;; q) P R (c+d) e := h.seq (liftHoare next)

theorem Hoare.post {p : Code ext depth} {P Q R : Assertion} {c : ℕ} {e : Env depth}
    (h : Hoare p P Q c e) (f : ∀ u, Q u → R u) : Hoare p P R c e :=
  h.weaken (fun _ => id) f le_rfl

theorem ScalarFrame.cell (h : ScalarFrame b s t) (i : ℕ) (same : t.scalar b i = s.scalar b i)
    (a : BankId) : t.scalar a i = s.scalar a i := by
  by_cases he : a = b
  · exact he.symm ▸ same
  · rw [h.scalar a he]

def zeros (count : NatExpr depth ext) (b : BankId) := tabulate count b .zero

theorem zeros_spec (s : Memory) (count : NatExpr 0 ext) (b : BankId) (h : count.read emptyEnv s = n) :
    Hoare (zeros count b) (· = s) (fun t => ScalarFrame b s t ∧ Holds b (0 : Vec n) t)
      (count.cost + 1 + n * 5) :=
  tabulate_spec emptyEnv s count b .zero 0 h (fun _ _ _ _ => rfl)

def copyVec (a b : BankId) : Extended 0 := tabulate (header 0) b (.load a idx)

theorem copy_spec (s : Memory) (a b : BankId) (x : Vec n)
    (hn : s.nat 0 0 = n) (hx : Holds a x s) :
    Hoare (copyVec a b) (· = s) (fun t => ScalarFrame b s t ∧ Holds b x t) (3 + n * 6) :=
  tabulate_spec emptyEnv s _ b (.load a idx) x hn fun i _ f eq =>
    (f.cell i eq a).trans (hx i)

inductive Bin where
  | add | sub | mul | div | min | max

def Bin.expr : Bin → ScalarExpr 1 true → ScalarExpr 1 true → ScalarExpr 1 true
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .min => fun x y => .min x y
  | .max => fun x y => .max x y

def Bin.op : Bin → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .min => Min.min
  | .max => Max.max

theorem Bin.eval (op : Bin) (e : Env 1) (s : Memory) (x y : ScalarExpr 1 true) :
    (op.expr x y).read e s = op.op (x.read e s) (y.read e s) := by cases op <;> rfl

def zipVec (op : Bin) (a b out : BankId) :=
  tabulate (header 0) out (op.expr (.load a idx) (.load b idx))

theorem zip_spec (s : Memory) (op : Bin) (a b out : BankId) (x y : Vec n)
    (hn : s.nat 0 0 = n) (hx : Holds a x s) (hy : Holds b y s) :
    Hoare (zipVec op a b out) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (fun i => op.op (x i) (y i)) t) (3 + n * 10) := by
  refine (tabulate_spec emptyEnv s (header 0) out (op.expr (.load a idx) (.load b idx))
    (fun i => op.op (x i) (y i)) hn ?_).mono ?_
  · intro i t h eq
    rw [Bin.eval]
    exact congrArg₂ op.op ((h.cell _ eq a).trans (hx i)) ((h.cell _ eq b).trans (hy i))
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    cases op <;> simp [Bin.expr, ScalarExpr.cost, NatExpr.cost, idx]

theorem add_spec (s : Memory) (a b out : BankId) (x y : Vec n)
    (hn : s.nat 0 0 = n) (hx : Holds a x s) (hy : Holds b y s) :
    Hoare (zipVec .add a b out) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (x+y) t) (3 + n * 10) :=
  zip_spec s .add a b out x y hn hx hy

theorem sub_spec (s : Memory) (a b out : BankId) (x y : Vec n)
    (hn : s.nat 0 0 = n) (hx : Holds a x s) (hy : Holds b y s) :
    Hoare (zipVec .sub a b out) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (x-y) t) (3 + n * 10) :=
  zip_spec s .sub a b out x y hn hx hy

def scaleVec (scalar a out : BankId) : Extended 0 :=
  tabulate (header 0) out (.mul (.load scalar (.lit 0)) (.load a idx))

theorem scale_spec (s : Memory) (scalar a out : BankId) (c : ℝ) (x : Vec n)
    (hne : scalar ≠ out) (hn : s.nat 0 0 = n) (hc : s.scalar scalar 0 = c) (hx : Holds a x s) :
    Hoare (scaleVec scalar a out) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (c • x) t) (3 + n * 9) := by
  refine tabulate_spec emptyEnv s (header 0) out (.mul (.load scalar (.lit 0)) (.load a idx))
    (c • x) hn ?_
  intro i t h eq
  change t.scalar scalar 0 * t.scalar a i = c * x i
  rw [h.scalar _ hne, hc, h.cell i eq a, hx i]

/-- A scalar reduction uses one cell, and charges initialization even for n=0. -/
def reduceSum (count : NatExpr 0 ext) (out : BankId) (x : ScalarExpr 1 ext) :=
  Code.store out (.lit 0) .zero ;; scatter count out (.lit 0) x

theorem reduce_spec (s : Memory) (count : NatExpr 0 ext) (out : BankId) (x : ScalarExpr 1 ext) (w : Vec n)
    (size : ∀ t, ScalarFrame out s t → count.read emptyEnv t = n)
    (read : ∀ (i : Fin n) t, ScalarFrame out s t → x.read (RealRAM.push i.val emptyEnv) t = w i) :
    Hoare (reduceSum count out x) (· = s)
      (fun t => ScalarFrame out s t ∧ t.scalar out 0 = ∑ i, w i)
      (3 + scatterCost count n (.lit 0) x) := by
  have init : Hoare (ext := ext) (.store out (.lit 0) .zero) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (0 : Vec 1) t) 3 := by
    rintro t ht; subst t
    refine ⟨⟨(ScalarFrame.refl out s).write 0 0, ?_⟩, le_rfl⟩
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (s.write out 0 0).scalar out 0 = 0
    simp
  apply init.bind
  intro u hu
  apply (scatter_spec emptyEnv u count out (.lit 0) x (fun _ => (0 : Fin 1)) w 0
    (size u hu.1) hu.2 (fun i t h => ⟨rfl, read i t (hu.1.trans h)⟩)).post
  intro t ht
  exact ⟨hu.1.trans ht.1, by simpa using ht.2 0⟩

def inner (a b out : BankId) (ext : Bool := true) : Code ext 0 :=
  reduceSum (.load 0 (.lit 0)) out (.mul (.load a (.index 0)) (.load b (.index 0)))

theorem inner_spec (s : Memory) (a b out : BankId) (x y : Vec n)
    (ha : a ≠ out) (hb : b ≠ out) (hn : s.nat 0 0 = n)
    (hx : Holds a x s) (hy : Holds b y s) (ext : Bool := true) :
    Hoare (inner a b out ext) (· = s)
      (fun t => ScalarFrame out s t ∧ t.scalar out 0 = dotProduct x y) (3 + (3 + n * 12)) := by
  refine reduce_spec (ext := ext) s (.load 0 (.lit 0)) out (.mul (.load a (.index 0)) (.load b (.index 0)))
    (fun i => x i * y i) ?_ ?_
  · intro t h
    change t.nat 0 0 = n
    rw [h.nat, hn]
  · intro i t h
    exact congrArg₂ (· * ·) (h.keep ha hx i) (h.keep hb hy i)

theorem squared_spec (s : Memory) (a out : BankId) (x : Vec n)
    (ha : a ≠ out) (hn : s.nat 0 0 = n) (hx : Holds a x s) :
    Hoare (inner a a out) (· = s)
      (fun t => ScalarFrame out s t ∧ t.scalar out 0 = ∑ i, (x i)^2) (3 + (3 + n * 12)) := by
  simpa [dotProduct, pow_two] using inner_spec s a a out x x ha ha hn hx hx

end
end RealRAM
