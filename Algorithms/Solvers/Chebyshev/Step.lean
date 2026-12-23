import Algorithms.Solvers.Chebyshev.Input

/-! One pass of the preconditioned Chebyshev method. The reusable
residual call leaves the current iterate and displacement in place. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Kernel Operator Momentum

variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G)
  {w i counter : ℕ} {s : Machine}

def query : Program :=
  lift (.seq (Preconditioned.applyA A 1 21)
    (.seq (Preconditioned.difference 21) (Preconditioned.applyB B)))

def cost (i : ℕ) :=
  let x := iterate A B z i
  A.cost z.a x + B.cost z.d (z.b - A.action z.a x)

def residual (i : ℕ) := B.action z.d (z.b - A.action z.a (iterate A B z i))

theorem query_spec (h : Snapshot A B z i counter w s) :
    ∃ t, ExecWithin w (query A B) s t (cost A B z i + 10*z.n + 14) ∧
      Snapshot A B z i counter w t ∧ Holds (view t) (extent A B z + z.n) (residual A B z i) ∧
      Changes A B z s t := by
  obtain ⟨a,b,f,ra,rd,rb,⟨hf,x⟩,c,fr⟩ := Preconditioned.residual_calls A B z.problem
    (buffers A B z) (x := iterate A B z i) ⟨h.fixed,h.vector⟩
  obtain ⟨t,run,eq,save⟩ := Registers.invokeWithin (by decide : 24 ≤ 29)
    (ra.seq (rd.seq rb))
  change view t = f at eq
  subst f
  have off := (offsets A.toStorage B.toStorage z).1
  have rest (j : ℕ) (hj : j < 1 ∨ 1+z.n ≤ j) (hj' : j < extent A B z ∨
      extent A B z + z.n + z.n ≤ j) : t.mem j = s.mem j := by
    refine fr.mem j ?_
    change j ∉ Set.Ico 1 (1+z.n) ∪ Set.Ico (extent A B z) (extent A B z + z.n + z.n)
    simp
    omega
  refine ⟨t,run.mono ?_,⟨hf,h.room,h.weights.keep save,x,?_⟩,c,⟨by simp,?_⟩⟩
  · change 4+A.cost z.a (iterate A B z i) + (10*z.n+6+
      (4+B.cost z.d (z.b - A.action z.a (iterate A B z i)))) ≤ _
    dsimp only [cost]
    omega
  · exact fun j => (rest _ (by omega) (by omega)).trans (h.momentum j)
  intro j hj
  simp [writable,limit] at hj
  exact rest j (by omega) (by omega)

def advanceVector : Program := .seq normalize (lift move)

theorem advanceVector_spec (h : Snapshot A B z i counter w s)
    (r : Holds (view s) (extent A B z + z.n) (residual A B z i)) :
    ∃ t, ExecWithin w advanceVector s t (22*z.n+27) ∧
      Preconditioned.Fixed A B z.problem (buffers A B z) w counter (view t) ∧
      Weights z.lower z.upper (i+1) t ∧
      Holds (view t) 1 (iterate A B z (i+1)) ∧
      Holds (view t) (extent A B z + z.n + z.n) (direction A B z (i+1)) ∧
      Changes A B z s t := by
  obtain ⟨a,init,wa,β,α,keep,mem⟩ := normalize_spec w h.weights
  have ha := h.fixed.retain keep fun j _ => congrFun mem j
  have ptr : (view a).regs 23 = .inl (extent A B z + z.n) := ha.corr
  have off := (offsets A.toStorage B.toStorage z).1
  have room := h.room
  unfold limit at room
  obtain ⟨f,run,k,x,v,fr⟩ := move_spec (n := z.n) (x := iterate A B z i)
    (v := direction A B z i) (r := residual A B z i) ha.toHeader ptr β α (by omega)
    (by omega : extent A B z + z.n + z.n + z.n < 2^w)
    (fun j => (congrFun mem _).trans (h.vector j))
    (fun j => (congrFun mem _).trans (h.momentum j))
    (fun j => (congrFun mem _).trans (r j))
  obtain ⟨t,finish,eq,save⟩ := Registers.invokeWithin (by decide : 24 ≤ 29) run
  change view t = f at eq
  subst f
  have next : direction A B z (i+1) =
      (c z.lower z.upper i / d z.lower z.upper i) • direction A B z i +
      ((4 * current z.lower z.upper i) / d z.lower z.upper i) • residual A B z i :=
    delta_succ ..
  rw [← next] at x v
  have main : iterate A B z i + direction A B z (i+1) = iterate A B z (i+1) := add_delta ..
  rw [main] at x
  refine ⟨t,(init.within.seq finish).mono (by omega),ha.retain k ?_,wa.keep save,x,v,
    ⟨by simp,?_⟩⟩
  · intro j hj
    change (j ≤ 0 ∨ 1+z.n ≤ j) ∧ j < extent A B z at hj
    exact fr j (by omega) (by omega)
  intro j hj
  simp [writable,limit] at hj
  exact (fr j (by omega) (by omega)).trans (congrFun mem j)

def update : Program := .seq (query A B) advanceVector

theorem update_spec (h : Snapshot A B z i counter w s) :
    ∃ t, ExecWithin w (update A B) s t (cost A B z i + 32*z.n+41) ∧
      Snapshot A B z (i+1) counter w t ∧ Changes A B z s t := by
  obtain ⟨a,first,ha,r,fa⟩ := query_spec A B z h
  obtain ⟨t,last,ht,coeff,x,v,ft⟩ := advanceVector_spec A B z ha r
  exact ⟨t,(first.seq last).mono (by omega),⟨ht,h.room,coeff,x,v⟩,fa.trans ft⟩

def body : Program :=
  .seq (update A B) (.op (.alu .wordAdd 17 ![17,1]))

theorem body_spec (hi : i < z.k) (h : LiveState A B z i w s) :
    ∃ t, ExecWithin w (body A B) s t (cost A B z i + 32*z.n+42) ∧
      LiveState A B z (i+1) w t ∧ Changes A B z s t := by
  obtain ⟨t,last,⟨ht,_,coeff,x,v⟩,ft⟩ := update_spec A B z h
  have inc : Exec (M := real) (r := 29) w (.op (.alu .wordAdd 17 ![17,1])) t (t.set 17 (.inl (i+1))) 1 :=
    exec_wordAdd (a := 17) (b := 1) ht.idx ht.one (Nat.lt_of_le_of_lt hi ht.fits)
  refine ⟨_,(last.seq inc.within).mono (by omega),
    ⟨?_,h.room,⟨coeff.center,coeff.spread,coeff.prev,coeff.curr,coeff.next⟩,x,v⟩,
    ⟨by simp,ft.mem⟩⟩
  exact ⟨⟨⟨ht.zero,ht.one,ht.rows⟩,ht.rate,ht.count,rfl,ht.mat,ht.precond,ht.rhs,
    ht.cur,ht.img,ht.res,ht.corr⟩,ht.len,ht.right,ht.data,ht.aux,ht.room,ht.fits,
    ht.sep,ht.saveCur,ht.saveImg⟩

end MatrixAlgorithms.Chebyshev.RAM
