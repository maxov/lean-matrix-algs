import RealRAM.Kernels

namespace RealRAM
noncomputable section

variable {s t : Mem} {a b : Bank} {n : ℕ}

/-- Sequential composition with the intermediate state available to the proof.
The continuation is a proof, not runtime code selection. -/
theorem Triple.bind {p q : Cmd} {P Q R : Assertion} {c d : ℕ} {e : Env}
    (h : Triple p P Q c e) (next : ∀ u, Q u → Triple q (· = u) R d e) :
    Triple (p ;; q) P R (c+d) e := h.seq (liftTriple next)

theorem Triple.post {p : Cmd} {P Q R : Assertion} {c : ℕ} {e : Env}
    (h : Triple p P Q c e) (f : ∀ u, Q u → R u) : Triple p P R c e :=
  h.weaken (fun _ => id) f le_rfl

theorem Frame.cell (h : Frame b s t) (i : ℕ) (same : t.real b i = s.real b i)
    (a : Bank) : t.real a i = s.real a i := by
  by_cases he : a = b
  · exact he.symm ▸ same
  · rw [h.real a he]

def zeros (count : Addr) (b : Bank) := tabulate count b .zero

theorem zeros_spec (s : Mem) (count : Addr) (b : Bank) (h : count.eval [] s = n) :
    Triple (zeros count b) (· = s) (fun t => Frame b s t ∧ Holds b (0 : Vec n) t)
      (count.cost + 1 + n * 5) :=
  tabulate_spec [] s count b .zero 0 h (fun _ _ _ _ => rfl)

def copyVec (a b : Bank) := tabulate (header 0) b (.load a idx)

theorem copy_spec (s : Mem) (a b : Bank) (x : Vec n)
    (hn : s.nat 0 0 = n) (hx : Holds a x s) :
    Triple (copyVec a b) (· = s) (fun t => Frame b s t ∧ Holds b x t) (3 + n * 6) :=
  tabulate_spec [] s _ b (.load a idx) x hn fun i _ f eq =>
    (f.cell i eq a).trans (hx i)

inductive Bin where
  | add | sub | mul | div | min | max

def Bin.expr : Bin → Expr → Expr → Expr
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .min => .min
  | .max => .max

def Bin.op : Bin → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .min => Min.min
  | .max => Max.max

theorem Bin.eval (op : Bin) (e : Env) (s : Mem) (x y : Expr) :
    (op.expr x y).eval e s = op.op (x.eval e s) (y.eval e s) := by cases op <;> rfl

def zipVec (op : Bin) (a b out : Bank) :=
  tabulate (header 0) out (op.expr (.load a idx) (.load b idx))

theorem zip_spec (s : Mem) (op : Bin) (a b out : Bank) (x y : Vec n)
    (hn : s.nat 0 0 = n) (hx : Holds a x s) (hy : Holds b y s) :
    Triple (zipVec op a b out) (· = s)
      (fun t => Frame out s t ∧ Holds out (fun i => op.op (x i) (y i)) t) (3 + n * 10) := by
  refine (tabulate_spec [] s (header 0) out (op.expr (.load a idx) (.load b idx))
    (fun i => op.op (x i) (y i)) hn ?_).mono ?_
  · intro i t h eq
    rw [Bin.eval]
    exact congrArg₂ op.op ((h.cell _ eq a).trans (hx i)) ((h.cell _ eq b).trans (hy i))
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    cases op <;> simp [Bin.expr, Expr.cost, Addr.cost, idx]

theorem add_spec (s : Mem) (a b out : Bank) (x y : Vec n)
    (hn : s.nat 0 0 = n) (hx : Holds a x s) (hy : Holds b y s) :
    Triple (zipVec .add a b out) (· = s)
      (fun t => Frame out s t ∧ Holds out (x+y) t) (3 + n * 10) :=
  zip_spec s .add a b out x y hn hx hy

theorem sub_spec (s : Mem) (a b out : Bank) (x y : Vec n)
    (hn : s.nat 0 0 = n) (hx : Holds a x s) (hy : Holds b y s) :
    Triple (zipVec .sub a b out) (· = s)
      (fun t => Frame out s t ∧ Holds out (x-y) t) (3 + n * 10) :=
  zip_spec s .sub a b out x y hn hx hy

def scaleVec (scalar a out : Bank) :=
  tabulate (header 0) out (.mul (.load scalar (.lit 0)) (.load a idx))

theorem scale_spec (s : Mem) (scalar a out : Bank) (c : ℝ) (x : Vec n)
    (hne : scalar ≠ out) (hn : s.nat 0 0 = n) (hc : s.real scalar 0 = c) (hx : Holds a x s) :
    Triple (scaleVec scalar a out) (· = s)
      (fun t => Frame out s t ∧ Holds out (c • x) t) (3 + n * 9) := by
  refine tabulate_spec [] s (header 0) out (.mul (.load scalar (.lit 0)) (.load a idx))
    (c • x) hn ?_
  intro i t h eq
  change t.real scalar 0 * t.real a i = c * x i
  rw [h.real _ hne, hc, h.cell i eq a, hx i]

/-- A scalar reduction uses one cell, and charges initialization even for n=0. -/
def reduceSum (count : Addr) (out : Bank) (x : Expr) :=
  Cmd.store out (.lit 0) .zero ;; scatter count out (.lit 0) x

theorem reduce_spec (s : Mem) (count : Addr) (out : Bank) (x : Expr) (w : Vec n)
    (size : ∀ t, Frame out s t → count.eval [] t = n)
    (read : ∀ (i : Fin n) t, Frame out s t → x.eval [i.val] t = w i) :
    Triple (reduceSum count out x) (· = s)
      (fun t => Frame out s t ∧ t.real out 0 = ∑ i, w i)
      (3 + scatterCost count n (.lit 0) x) := by
  have init : Triple (.store out (.lit 0) .zero) (· = s)
      (fun t => Frame out s t ∧ Holds out (0 : Vec 1) t) 3 := by
    rintro t ht; subst t
    refine ⟨⟨(Frame.refl out s).write 0 0, ?_⟩, le_rfl⟩
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (s.write out 0 0).real out 0 = 0
    simp
  apply init.bind
  intro u hu
  apply (scatter_spec [] u count out (.lit 0) x (fun _ => (0 : Fin 1)) w 0
    (size u hu.1) hu.2 (fun i t h => ⟨rfl, read i t (hu.1.trans h)⟩)).post
  intro t ht
  exact ⟨hu.1.trans ht.1, by simpa using ht.2 0⟩

def inner (a b out : Bank) :=
  reduceSum (header 0) out (.mul (.load a idx) (.load b idx))

theorem inner_spec (s : Mem) (a b out : Bank) (x y : Vec n)
    (ha : a ≠ out) (hb : b ≠ out) (hn : s.nat 0 0 = n)
    (hx : Holds a x s) (hy : Holds b y s) :
    Triple (inner a b out) (· = s)
      (fun t => Frame out s t ∧ t.real out 0 = dotProduct x y) (3 + (3 + n * 12)) := by
  refine reduce_spec s (header 0) out (.mul (.load a idx) (.load b idx))
    (fun i => x i * y i) ?_ ?_
  · intro t h
    change t.nat 0 0 = n
    rw [h.nat, hn]
  · intro i t h
    exact congrArg₂ (· * ·) (h.keep ha hx i) (h.keep hb hy i)

theorem squared_spec (s : Mem) (a out : Bank) (x : Vec n)
    (ha : a ≠ out) (hn : s.nat 0 0 = n) (hx : Holds a x s) :
    Triple (inner a a out) (· = s)
      (fun t => Frame out s t ∧ t.real out 0 = ∑ i, (x i)^2) (3 + (3 + n * 12)) := by
  simpa [dotProduct, pow_two] using inner_spec s a a out x x ha ha hn hx hx

end
end RealRAM
