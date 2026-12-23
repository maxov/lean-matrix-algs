import Algorithms.Solvers.Chebyshev.Input

/-! One pass of the preconditioned Chebyshev method. The reusable
residual call leaves the current iterate and displacement in place. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Kernel Operator Momentum

variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G)
  {w i counter : ℕ} {s : Machine}

def queryAt (cur img : Reg) : Program :=
  lift (.seq (Preconditioned.applyA A cur img)
    (.seq (Preconditioned.difference img) (Preconditioned.applyB B)))

def cost (i : ℕ) :=
  let x := iterate A B z i
  A.cost z.a x + B.cost z.d (z.b - A.action z.a x)

def residual (i : ℕ) := B.action z.d (z.b - A.action z.a (iterate A B z i))

/-- In a packed call the image and residual may share storage. The
correction and displacement occupy the two following vectors. -/
abbrev ChangesAt (buf : Preconditioned.Buffers) : Machine → Machine → Prop :=
  Frame Set.univ (Set.Ico (buf.out+1) (buf.out+1+z.n) ∪ Set.Ico buf.image (buf.image+3*z.n))

variable {buf : Preconditioned.Buffers}

theorem queryAt_spec (off : buf.correction = buf.image + z.n) (h : StateAt A B z buf i counter w s) :
    ∃ t, ExecWithin w (queryAt A B buf.curReg buf.imgReg) s t (cost A B z i + 10*z.n + 14) ∧
      StateAt A B z buf i counter w t ∧ Holds (view t) (buf.image + z.n) (residual A B z i) ∧
      ChangesAt z buf s t := by
  obtain ⟨a,b,f,ra,rd,rb,⟨hf,x⟩,c,fr⟩ := Preconditioned.residual_calls A B z.problem
    buf (x := iterate A B z i) ⟨h.fixed,h.vector⟩
  obtain ⟨t,run,eq,save⟩ := Registers.invokeWithin (by decide : 24 ≤ 29)
    (ra.seq (rd.seq rb))
  change view t = f at eq
  subst f
  have before : buf.out+1+z.n ≤ buf.image := h.fixed.sep.1
  have rest (j : ℕ) (hj : j < buf.out+1 ∨ buf.out+1+z.n ≤ j) (hj' : j < buf.image ∨
      buf.image + z.n + z.n ≤ j) : t.mem j = s.mem j := by
    refine fr.mem j ?_
    change j ∉ Set.Ico (buf.out+1) (buf.out+1+z.n) ∪ Set.Ico buf.image (buf.correction + z.n)
    simp
    omega
  refine ⟨t,run.mono ?_,⟨hf,h.room,h.weights.keep save,x,?_⟩,by rw [← off]; exact c,⟨by simp,?_⟩⟩
  · change 4+A.cost z.a (iterate A B z i) + (10*z.n+6+
      (4+B.cost z.d (z.b - A.action z.a (iterate A B z i)))) ≤ _
    dsimp only [cost]
    omega
  · exact fun j => (rest _ (by omega) (by omega)).trans (h.momentum j)
  intro j hj
  simp at hj
  exact rest j (by omega) (by omega)

def advanceVectorAt (cur : Reg) : Program := .seq normalize (lift (moveAt cur))

theorem advanceVectorAt_spec (off : buf.correction = buf.image + z.n) (h : StateAt A B z buf i counter w s)
    (r : Holds (view s) (buf.image + z.n) (residual A B z i)) :
    ∃ t, ExecWithin w (advanceVectorAt buf.curReg) s t (22*z.n+27) ∧
      Preconditioned.Fixed A B z.problem buf w counter (view t) ∧
      Weights z.lower z.upper (i+1) t ∧
      Holds (view t) (buf.out+1) (iterate A B z (i+1)) ∧
      Holds (view t) (buf.image + z.n + z.n) (direction A B z (i+1)) ∧
      ChangesAt z buf s t := by
  obtain ⟨a,init,wa,β,α,keep,mem⟩ := normalize_spec w h.weights
  have ha := h.fixed.retain keep fun j _ => congrFun mem j
  have ptr : (view a).regs 23 = .inl (buf.image + z.n) := ha.corr.trans (congrArg Sum.inl off)
  have before : buf.out+1+z.n ≤ buf.image := h.fixed.sep.1
  have room := h.room
  obtain ⟨f,run,k,x,v,fr⟩ := moveAt_spec (n := z.n) (x := iterate A B z i)
    (v := direction A B z i) (r := residual A B z i) ha.toHeader ptr β α
    ha.cur ha.saveCur.1 (by omega)
    (by omega : buf.image + z.n + z.n + z.n < 2^w)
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
    change (j ≤ buf.out ∨ buf.out+1+z.n ≤ j) ∧ j < buf.image at hj
    exact fr j (by omega) (by omega)
  intro j hj
  simp at hj
  exact (fr j (by omega) (by omega)).trans (congrFun mem j)

def updateAt (cur img : Reg) : Program := .seq (queryAt A B cur img) (advanceVectorAt cur)

theorem updateAt_spec (off : buf.correction = buf.image + z.n) (h : StateAt A B z buf i counter w s) :
    ∃ t, ExecWithin w (updateAt A B buf.curReg buf.imgReg) s t (cost A B z i + 32*z.n+41) ∧
      StateAt A B z buf (i+1) counter w t ∧ ChangesAt z buf s t := by
  obtain ⟨a,first,ha,r,fa⟩ := queryAt_spec A B z off h
  obtain ⟨t,last,ht,coeff,x,v,ft⟩ := advanceVectorAt_spec A B z off ha r
  exact ⟨t,(first.seq last).mono (by omega),⟨ht,h.room,coeff,x,v⟩,fa.trans ft⟩

def bodyAt (cur img : Reg) : Program :=
  .seq (updateAt A B cur img) (.op (.alu .wordAdd 17 ![17,1]))

theorem bodyAt_spec (off : buf.correction = buf.image + z.n) (hi : i < z.k) (h : StateAt A B z buf i i w s) :
    ∃ t, ExecWithin w (bodyAt A B buf.curReg buf.imgReg) s t (cost A B z i + 32*z.n+42) ∧
      StateAt A B z buf (i+1) (i+1) w t ∧ ChangesAt z buf s t := by
  obtain ⟨t,last,⟨ht,_,coeff,x,v⟩,ft⟩ := updateAt_spec A B z off h
  have inc : Exec (M := real) (r := 29) w (.op (.alu .wordAdd 17 ![17,1])) t (t.set 17 (.inl (i+1))) 1 :=
    exec_wordAdd (a := 17) (b := 1) ht.idx ht.one (Nat.lt_of_le_of_lt hi ht.fits)
  refine ⟨_,(last.seq inc.within).mono (by omega),
    ⟨?_,h.room,⟨coeff.center,coeff.spread,coeff.prev,coeff.curr,coeff.next⟩,x,v⟩,
    ⟨by simp,ft.mem⟩⟩
  have cur : embed buf.curReg ≠ 17 := fun eq => ht.saveCur.2 (embed.injective eq)
  have img : embed buf.imgReg ≠ 17 := fun eq => ht.saveImg.2 (embed.injective eq)
  exact ⟨⟨⟨ht.zero,ht.one,ht.rows⟩,ht.rate,ht.count,rfl,ht.mat,ht.precond,ht.rhs,
    (Function.update_of_ne cur _ _).trans ht.cur,(Function.update_of_ne img _ _).trans ht.img,
    ht.res,ht.corr⟩,ht.len,ht.right,ht.data,ht.aux,ht.room,ht.fits,
    ht.sep,ht.saveCur,ht.saveImg⟩

/-- The standalone request uses register one as the address of its iterate. -/
def query := queryAt A B 1 21
def advanceVector := advanceVectorAt 1
def update := updateAt A B 1 21
def body := bodyAt A B 1 21

theorem query_spec (h : Snapshot A B z i counter w s) :
    ∃ t, ExecWithin w (query A B) s t (cost A B z i + 10*z.n + 14) ∧
      Snapshot A B z i counter w t ∧ Holds (view t) (extent A B z + z.n) (residual A B z i) ∧
      Changes A B z s t :=
  queryAt_spec A B z (buf := buffers A B z) rfl h

theorem advanceVector_spec (h : Snapshot A B z i counter w s)
    (r : Holds (view s) (extent A B z + z.n) (residual A B z i)) :
    ∃ t, ExecWithin w advanceVector s t (22*z.n+27) ∧
      Preconditioned.Fixed A B z.problem (buffers A B z) w counter (view t) ∧
      Weights z.lower z.upper (i+1) t ∧
      Holds (view t) 1 (iterate A B z (i+1)) ∧
      Holds (view t) (extent A B z + z.n + z.n) (direction A B z (i+1)) ∧
      Changes A B z s t :=
  advanceVectorAt_spec A B z (buf := buffers A B z) rfl h r

theorem update_spec (h : Snapshot A B z i counter w s) :
    ∃ t, ExecWithin w (update A B) s t (cost A B z i + 32*z.n+41) ∧
      Snapshot A B z (i+1) counter w t ∧ Changes A B z s t :=
  updateAt_spec A B z (buf := buffers A B z) rfl h

theorem body_spec (hi : i < z.k) (h : LiveState A B z i w s) :
    ∃ t, ExecWithin w (body A B) s t (cost A B z i + 32*z.n+42) ∧
      LiveState A B z (i+1) w t ∧ Changes A B z s t :=
  bodyAt_spec A B z (buf := buffers A B z) rfl hi h

end MatrixAlgorithms.Chebyshev.RAM
