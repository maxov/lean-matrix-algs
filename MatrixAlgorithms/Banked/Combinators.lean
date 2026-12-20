import RealRAM.Realization
import MatrixAlgorithms.Banked.OperatorService
import MatrixAlgorithms.Banked.VectorAdd

namespace RealRAM
noncomputable section

/-- Two current elements and one runtime scalar. Occurrences are expanded
individually, so using the parameter twice pays for two loads. -/
inductive Body where
  | left | right | param | zero | one
  | add (x y : Body) | sub (x y : Body) | mul (x y : Body) | div (x y : Body)

namespace Body

def eval (u v a : ℝ) : Body → ℝ
  | .left => u
  | .right => v
  | .param => a
  | .zero => 0
  | .one => 1
  | .add x y => x.eval u v a + y.eval u v a
  | .sub x y => x.eval u v a - y.eval u v a
  | .mul x y => x.eval u v a * y.eval u v a
  | .div x y => x.eval u v a / y.eval u v a

def emit (u v a : ScalarExpr 1) : Body → ScalarExpr 1
  | .left => u
  | .right => v
  | .param => a
  | .zero => .zero
  | .one => .one
  | .add x y => .add (x.emit u v a) (y.emit u v a)
  | .sub x y => .sub (x.emit u v a) (y.emit u v a)
  | .mul x y => .mul (x.emit u v a) (y.emit u v a)
  | .div x y => .div (x.emit u v a) (y.emit u v a)

theorem correct (p : Body) (u v a : ScalarExpr 1) (e : Env 1) (s : Memory) :
    (p.emit u v a).read e s = p.eval (u.read e s) (v.read e s) (a.read e s) := by
  induction p <;> simp [emit,ScalarExpr.read,eval, *]

def expr (p : Body) (u v a : ℕ) :=
  p.emit (.load u (.index 0)) (.load v (.index 0)) (.load a (.lit 0))

def zip (p : Body) (u v a o : ℕ) : Program :=
  tabulate (.load 0 (.lit 0)) o (p.expr u v a)

def fee (p : Body) (n : ℕ) := 3 + n * (1 + (p.expr 0 0 0).cost + 1 + 2)

theorem expr_cost (p : Body) (u v a : ℕ) : (p.expr u v a).cost = (p.expr 0 0 0).cost := by
  induction p <;> simp_all [expr,emit,ScalarExpr.cost]

def axpy := add left (mul param right)
def scale := mul param left
def plus := add left right
def minus := sub left right

variable {n m : ℕ}

theorem zip_spec (p : Body) (u v a o : ℕ) (x y : Vec n) (η : ℝ) (s : Memory)
    (hne : a ≠ o) (hn : s.nat 0 0 = n) (hx : Holds u x s) (hy : Holds v y s)
    (hη : s.scalar a 0 = η) :
    Hoare (p.zip u v a o) (· = s)
      (fun t => ScalarFrame o s t ∧ Holds o (fun i => p.eval (x i) (y i) η) t) (p.fee n) := by
  apply (tabulate_spec emptyEnv s (.load 0 (.lit 0)) o (p.expr u v a)
    (fun i => p.eval (x i) (y i) η) hn ?_).mono
  · simp [tabCost,fee,expr_cost p u v a,NatExpr.cost]
  intro i t f e
  rw [expr,correct]
  change p.eval (t.scalar u i) (t.scalar v i) (t.scalar a 0) = _
  rw [f.cell i e u, f.cell i e v, hx i, hy i, f.scalar _ hne,hη]

def zipWith {X : Type} (L : Layout X) (p : Body) (u v a o : ℕ) (hne : a ≠ o)
    (args : X → PairInput) (param : X → ℝ)
    (read : ∀ x s, L.holds x s → s.nat 0 0 = (args x).n ∧ Holds u (args x).x s ∧
      Holds v (args x).y s ∧ s.scalar a 0 = param x) :
    Realization L (vectorLayout o) (GraphOf fun x =>
      ⟨(args x).n,fun i => p.eval ((args x).x i) ((args x).y i) (param x)⟩) false where
  time x := p.fee (args x).n
  writes := scalarBank o
  impl := {
    program := p.zip u v a o
    correct := by
      intro x s h
      obtain ⟨hn,hx,hy,hη⟩ := read x s h
      obtain ⟨⟨f,z⟩,tm⟩ := p.zip_spec u v a o _ _ _ s hne hn hx hy hη s rfl
      exact ⟨⟨f.frame,_,rfl,(congrFun (congrFun f.nat 0) 0).trans hn,z⟩,tm⟩ }

def map {X : Type} (L : Layout X) (p : Body) (u a o : ℕ) (hne : a ≠ o)
    (args : X → Packed) (param : X → ℝ)
    (read : ∀ x s, L.holds x s → vectorRep u (args x) s ∧ s.scalar a 0 = param x) :=
  p.zipWith L u u a o hne (fun x => ⟨(args x).n,(args x).x,(args x).x⟩) param
    fun x s h => let ⟨⟨hn,hx⟩,ha⟩ := read x s h; ⟨hn,hx,hx,ha⟩

/-- Left to right, starting at zero. The second argument is the next entry. -/
def fold (p : Body) (x : Vec n) : ℕ → ℝ
  | 0 => 0
  | i+1 => p.eval (p.fold x i) (pad x i) 0

def foldExpr (p : Body) (u o : ℕ) :=
  p.emit (.load o (.lit 0)) (.load u (.index 0)) .zero

def foldLeft (p : Body) (u o : ℕ) (ne : u ≠ o) :
    Realization (vectorLayout u) (scalarLayout o) (GraphOf fun x => p.fold x.x x.n) false where
  time x := 3 + (3 + x.n * (1 + (p.foldExpr u o).cost + 1 + 2))
  writes := scalarBank o
  impl := {
    program := .store o (.lit 0) .zero ;;
      .forRange (.load 0 (.lit 0)) (.store o (.lit 0) (p.foldExpr u o))
    correct := by
      intro x s hs
      let I := fun k t => ScalarFrame o s t ∧ t.scalar o 0 = p.fold x.x k
      have init : Hoare (ext := false) (.store o (.lit 0) .zero) (· = s) (I 0) 3 := by
        intro t ht; subst t
        exact ⟨⟨(ScalarFrame.refl _ _).write 0 0,show (s.write o 0 0).scalar o 0 = 0 by simp⟩,le_rfl⟩
      have loop : Hoare (ext := false)
          (.forRange (.load 0 (.lit 0)) (.store o (.lit 0) (p.foldExpr u o)))
          (I 0) (I x.n) (3 + x.n * (1 + (p.foldExpr u o).cost + 1 + 2)) := by
        apply Hoare.loop_const _ x.n I (1 + (p.foldExpr u o).cost + 1)
        · exact fun t h => ⟨(congrFun (congrFun h.1.nat 0) 0).trans hs.1,h⟩
        rintro i hi t ⟨f,h⟩
        let j : Fin x.n := ⟨i,hi⟩
        refine ⟨⟨f.write _ _,?_⟩,le_rfl⟩
        change (t.write o 0 ((p.foldExpr u o).read (push i emptyEnv) t)).scalar o 0 = _
        rw [read_write,ite_eq_left rfl,foldExpr,correct,fold]
        change p.eval (t.scalar o 0) (t.scalar u i) 0 = _
        rw [h, f.keep ne hs.2 j, pad_val x.x j]
      obtain ⟨⟨f,h⟩,tm⟩ := init.seq loop s rfl
      exact ⟨⟨f.frame,_,rfl,h⟩,tm⟩ }

def copy (u o : ℕ) : Realization (vectorLayout u) (vectorLayout o) (GraphOf id) false where
  time x := 3 + x.n * 6
  writes := scalarBank o
  impl := {
    program := tabulate (.load 0 (.lit 0)) o (.load u (.index 0))
    correct := by
      rintro x s ⟨hn,hx⟩
      obtain ⟨⟨f,y⟩,tm⟩ := tabulate_spec (ext := false) emptyEnv s (.load 0 (.lit 0)) o
        (.load u (.index 0)) x.x hn (fun i _ f e => (f.cell i e u).trans (hx i)) s rfl
      exact ⟨⟨f.frame,_,rfl,(congrFun (congrFun f.nat 0) 0).trans hn,y⟩,tm⟩ }

end Body
end
end RealRAM
