import Algorithms.Solvers.Chebyshev.Step
import Algorithms.Solvers.Preconditioning.Prepared
import Computation.Algebraic.Literal

/-! A callable Chebyshev solver for a compatible factor. The matrix,
factor and right-hand side may occupy independent slices. The output
and three temporary vectors share a single trailing region. The spectral
interval is fixed to [1/3,1] and the initial iterate is zero. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Kernel Operator Momentum
variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G)
    {p q b u w T : ℕ} {s : Machine}

private def constants : Program :=
  .seq (.op (.const 15 (.rational (1/3)))) <| .seq (.op (.const 24 (.rational (8/3)))) <|
  .seq (.op (.const 25 (.rational (4/9)))) <| .seq (.op (.const 26 (.rational 0))) <|
  .seq (.op (.const 27 (.rational 1))) (.op (.const 28 (.rational 2)))

private def unitRate (z : Input F G) := { z.problem with rate := 1 }

private theorem constants_spec
    (h : Preconditioned.Fixed A B (unitRate z)
      (Preconditioned.trailing z.n p q b u) w 0 (view s))
    (lo : z.lower = 1/3) (hi : z.upper = 1) :
    ∃ t, Exec w constants s t 6 ∧
      Preconditioned.Fixed A B z.problem (Preconditioned.trailing z.n p q b u) w 0 (view t) ∧
      Weights z.lower z.upper 0 t ∧
      t.mem = s.mem := by
  refine ⟨_,thenDo 5 (exec_rational w (1/3)) <| thenDo 4 (exec_rational w (8/3)) <|
    thenDo 3 (exec_rational w (4/9)) <| thenDo 2 exec_zero <| thenDo 1 exec_one (exec_rational w 2),
    ⟨⟨⟨h.zero,h.one,h.rows⟩,?_,h.count,h.idx,h.mat,h.precond,h.rhs,
      h.cur,h.img,h.res,h.corr⟩,
      h.len,h.right,h.data,h.aux,h.room,h.fits,h.sep,h.saveCur,h.saveImg⟩,
    ⟨?_,?_,rfl,rfl,?_⟩,rfl⟩
  · change Sum.inr (α := ℕ) ((1/3:ℚ) : ℝ) = .inr z.lower
    norm_num [lo]
  · change Sum.inr (α := ℕ) ((8/3:ℚ) : ℝ) = .inr (2*(z.upper+z.lower))
    norm_num [lo,hi]
  · change Sum.inr (α := ℕ) ((4/9:ℚ) : ℝ) = .inr ((z.upper-z.lower)^2)
    norm_num [lo,hi]
  change Sum.inr (α := ℕ) ((2:ℚ) : ℝ) = .inr (2*weight z.lower z.upper 0)
  norm_num [weight]

private def beginZero : Program :=
  .seq (lift Preconditioned.startZero) (.seq constants (lift clear))

private theorem beginZero_spec
    (ready : Preconditioned.Prepared A B z.problem w p q b u (view s))
    (lo : z.lower = 1/3) (hi : z.upper = 1) (zero : z.x = 0)
    (room : u+1+4*z.n < 2^w) :
    ∃ t, Exec w beginZero s t (8*z.n+23) ∧
      StateAt A B z (Preconditioned.trailing z.n p q b u) 0 0 w t ∧
      Outside (view s) (view t) u (1+4*z.n) := by
  have initial : Preconditioned.Prepared A B (unitRate z) w p q b u (view s) :=
    ⟨ready.toHeader,ready.count,ready.mat,ready.precond,ready.rhs,ready.out,ready.right,
      ready.data,ready.aux,ready.left,ready.middle,ready.last,ready.room,ready.fits⟩
  obtain ⟨a,init,⟨fixed,x⟩,rest⟩ := Preconditioned.startZero_spec initial rfl
  obtain ⟨d,start,eq,_⟩ := Registers.invoke (by decide : 24 ≤ 29) init
  change view d = a at eq
  subst a
  obtain ⟨e,set,h,c,mem⟩ := constants_spec A B z fixed lo hi
  obtain ⟨f,fill,k,v,fr⟩ := clear_spec (n := z.n) (p := u+1+z.n+z.n) h.toHeader h.corr
    (by omega : u+1+z.n+z.n+z.n+z.n < 2^w)
  obtain ⟨t,last,eq,save⟩ := Registers.invoke (by decide : 24 ≤ 29) fill
  change view t = f at eq
  subst f
  change Outside (view s) (view d) u (z.n+1) at rest
  rw [show 8*z.n+23 = 4*z.n+12+(6+(4*z.n+5)) by omega]
  refine ⟨_,start.seq (set.seq last),⟨h.retain k ?_,?_,c.keep save,?_,?_⟩,?_⟩
  · intro j hj
    change _ ∧ j < u+1+z.n at hj
    exact fr _ (by omega)
  · change u+1+z.n+3*z.n < 2^w
    omega
  · rw [iterate,solve_zero,zero]
    exact fun i => (fr (u+1+i.val) (by omega)).trans ((congrFun mem _).trans (x i))
  · rw [direction,delta_zero]
    exact v
  exact fun i hi => (fr i (by omega)).trans ((congrFun mem _).trans (rest i (by omega)))

def fromZero : Program :=
  .seq beginZero (.loop (belowLength 17 16) (bodyAt A B 21 22))

def fromZeroCost (n k T : ℕ) := 8*n+25+k*(T+32*n+44)

/-- The steady-state buffers occupy four vectors and one length cell. The
operator time bound may depend on the input but must hold along this
trajectory. No spectral hypothesis is required for execution. -/
theorem fromZero_spec
    (ready : Preconditioned.Prepared A B z.problem w p q b u (view s))
    (lo : z.lower = 1/3) (hi : z.upper = 1) (zero : z.x = 0)
    (room : u+1+4*z.n < 2^w) (costs : ∀ i < z.k, cost A B z i ≤ T) :
    ∃ t, ExecWithin w (fromZero A B) s t (fromZeroCost z.n z.k T) ∧
      Preconditioned.Fixed A B z.problem (Preconditioned.trailing z.n p q b u)
        w z.k (view t) ∧
      Holds (view t) (u+1) (iterate A B z z.k) ∧ Outside (view s) (view t) u (1+4*z.n) := by
  obtain ⟨a,init,h,rest⟩ := beginZero_spec A B z ready lo hi zero room
  let buf := Preconditioned.trailing z.n p q b u
  let I (i : ℕ) (t : Machine) :=
    StateAt A B z buf i i w t ∧ Outside (view s) (view t) u (1+4*z.n)
  have step (i : ℕ) (d : Machine) (st : I i d) (idx : i < z.k) :
      ∃ t, ExecWithin w (bodyAt A B 21 22) d t (T+32*z.n+42) ∧ I (i+1) t := by
    obtain ⟨t,run,next,fr⟩ := bodyAt_spec A B z (buf := buf) rfl idx st.1
    refine ⟨_,run.mono (by have := costs i idx; omega),next,fun j hj =>
      (fr.mem j ?_).trans (st.2 j hj)⟩
    simp only [buf,Preconditioned.trailing,Set.mem_union,Set.mem_Ico]
    omega
  obtain ⟨t,loop,out,frame⟩ := scan 17 16 (show z.k < 2^w from ready.fits) I
    (fun _ _ h => ⟨h.1.fixed.idx,h.1.fixed.count⟩) ⟨h,rest⟩ step
  refine ⟨_,(init.within.seq loop).mono ?_,out.fixed,out.vector,frame⟩
  unfold fromZeroCost
  rw [show T+32*z.n+42+2 = T+32*z.n+44 by omega]
  omega

end MatrixAlgorithms.Chebyshev.RAM
