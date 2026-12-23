import Algorithms.Machine.Randomness.Sampling.Inverse.Step

/-! A fixed number of bisections, with an exact execution time
independent of the ticket or any monotonicity of the formula. -/
noncomputable section
namespace RAMLib.Random.Inverse
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Formula
variable {w R i a b k : ℕ} {j : Fin R} {g : Grid} {s : Data real 32} {e : Expr}

def loop (e : Expr) : Code real 32 := .loop (belowLength 25 24) (step e)

theorem step_spec (h : State g j i a b s) (f : g.Fits w) (room : e.depth ≤ 11)
    (lt : i < g.bits) (gap : b = a+2^(k+1)) (le : b ≤ 2^g.bits) :
    ∃ t l r, Exec w (step e) s t ((6+e.cost g.terms)+(3+2)) ∧ State g j (i+1) l r t ∧
      t.mem = s.mem ∧ r = l+2^k ∧ r ≤ 2^g.bits ∧
      bisect (g.test e j) (k+1) a b = bisect (g.test e j) k l r := by
  have pow := Nat.two_pow_pos k
  rw [pow_succ] at gap
  let m := (a+b)/2
  have pos : 0 < m := by unfold m; omega
  have hi : m < 2^g.bits := by unfold m; omega
  have fit : m < 2^w := by have := f.size; omega
  have one : 1 < 2^w := by have := f.two; omega
  have inc : i+1 < 2^w := Nat.lt_of_le_of_lt lt f.steps
  obtain ⟨u,run,p,mid,val,mem⟩ := evaluate h f (by omega) le room
  have cond := lt_eval (K := ℝ) w p.ticket val
  have test : g.test e j m = decide (point j < g.cumulative e j m) := by
    simp [Grid.test,InverseCDF.test,pos.ne',hi.ne]
  by_cases yes : point j < g.cumulative e j m
  · have take : (Cond.test (M := real) .lt ![30,0]).eval w u = some true :=
      cond.trans (by exact congrArg some (decide_eq_true yes))
    refine ⟨_,a,m,run.seq ((Cslib.Program.Exec.branch_pos (n := 2) take
      ((exec_copy mid fit).seq (exec_copy (n := m) (by exact mid) fit))).seq
      ((exec_word one).seq (exec_wordAdd (u := i) (v := 1) (by exact p.idx) rfl inc))),
      ⟨⟨p.terms,p.len,p.radius,p.offset,p.mesh,p.ticket,p.den⟩,p.lo,rfl,rfl⟩,
      mem,by unfold m; omega,hi.le,?_⟩
    simp only [bisect,show (a+b)/2 = m by rfl,test,decide_eq_true yes,↓reduceIte]
  have skip : (Cond.test (M := real) .lt ![30,0]).eval w u = some false :=
    cond.trans (by exact congrArg some (decide_eq_false yes))
  refine ⟨_,m,b,run.seq ((Cslib.Program.Exec.branch_neg (n := 1) skip
    (exec_copy mid fit)).seq
    ((exec_word one).seq (exec_wordAdd (u := i) (v := 1) (by exact p.idx) rfl inc))),
    ⟨⟨p.terms,p.len,p.radius,p.offset,p.mesh,p.ticket,p.den⟩,rfl,p.hi,rfl⟩,
    mem,by unfold m; omega,le,?_⟩
  simp [bisect,show (a+b)/2 = m by rfl,test,yes]

theorem loop_spec (f : g.Fits w) (room : e.depth ≤ 11)
    (h : State g j i a b s) (rem : i+k = g.bits)
    (gap : b = a+2^k) (le : b ≤ 2^g.bits) :
    ∃ t, Exec w (loop e) s t (k*((6+e.cost g.terms)+(3+2)+2)+2) ∧
      Params g j t ∧ t.regs 21 = .inl (bisect (g.test e j) k a b) ∧ t.mem = s.mem := by
  induction k generalizing s i a b with
  | zero =>
    have eq : i = g.bits := by omega
    rw [zero_mul,zero_add]
    exact ⟨_,.loop_exit ((belowLength_eval f.steps eq.le h.idx h.len).trans
      (by simp [eq])),h.toParams,h.lo,rfl⟩
  | succ k ih =>
    have lt : i < g.bits := by omega
    obtain ⟨u,l,r,run,p,m,d,le',eq⟩ := step_spec h f room lt gap le
    obtain ⟨t,ex,params,res,mem⟩ := ih p (by omega) d le'
    rw [eq,show (k+1)*((6+e.cost g.terms)+(3+2)+2)+2 =
        ((6+e.cost g.terms)+(3+2))+(k*((6+e.cost g.terms)+(3+2)+2)+2)+2 by
      rw [Nat.succ_mul]; omega]
    exact ⟨_,.loop_iter ((belowLength_eval f.steps lt.le h.idx h.len).trans
      (by simp [lt])) run ex,params,res,mem.trans m⟩

end RAMLib.Random.Inverse
