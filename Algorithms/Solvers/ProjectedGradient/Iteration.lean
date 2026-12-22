import Algorithms.Solvers.Preconditioning.Iteration
import Algorithms.Solvers.ProjectedGradient.Projection

/-!
# Projected gradient descent on a stored operator

The box is part of the persistent input. The gradient step uses the ordinary
preconditioned iteration with identity preconditioner. This charges the copy
of the residual as well as both in-place projection passes.
-/
namespace MatrixAlgorithms.Projected
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
open Preconditioned (Buffers Changes Fixed live standard Update)
noncomputable section

structure Input (F : Shape) where
  n : ℕ
  a : F n n
  box : Box n
  x : Vec n
  b : Vec n
  rate : ℝ
  k : ℕ

variable {F : Shape} (A : Family F) (z : Input F)

def pack : Preconditioned.Input F Box.DataShape :=
  ⟨z.n,z.a,(⟨rfl⟩,z.box),z.x,z.b,z.rate,z.k⟩

def enc : ValueEncoding real (Input F) :=
  (Preconditioned.enc A Box.bounds).comap pack (by
    rintro ⟨n,a,C,x,b,r,k⟩ ⟨m,d,E,v,c,s,l⟩ eq
    simp only [pack,Preconditioned.Input.mk.injEq] at eq
    obtain ⟨rfl,ha,hC,hx,hb,rfl,rfl⟩ := eq
    have h : C = E := congrArg Prod.snd (eq_of_heq hC)
    rw [eq_of_heq ha,h,eq_of_heq hx,eq_of_heq hb])

def update (cur img : Reg) : Block :=
  .seq (Preconditioned.iteration A Box.bounds cur img) (Box.projection cur)

def work (x : Vec z.n) := A.cost z.a x + 50*z.n + 35

theorem update_spec (buf : Buffers) :
    Update A Box.bounds (pack z) buf (update A buf.curReg buf.imgReg)
      (z.box.step (A.action z.a) z.b z.rate) (work A z) := by
  intro i w x s hs
  obtain ⟨d,calls,⟨h,v⟩,fr⟩ := Preconditioned.calls A Box.bounds (pack z) buf hs
  have run := calls.exec A Box.bounds (pack z) buf
  have sep := h.sep
  unfold Preconditioned.Separated at sep
  change _ ∧ _ ∧ _ ∧ buf.aux + z.box.cells.length < buf.image ∧
    _ ∧ _ ∧ (buf.aux + z.box.cells.length ≤ buf.out ∨ buf.out+1+z.n ≤ buf.aux) ∧ _ at sep
  have := h.room
  dsimp only [pack] at sep this
  obtain ⟨t,clip,out,k,rest⟩ := z.box.projection_spec (w := w) h.toHeader h.precond h.cur h.saveCur.1
    h.aux v (by omega) (by omega) (by omega)
  have fr' : Changes (pack z) buf d t := Preconditioned.writes_frame rest (.inl rfl)
  refine ⟨t,(run.seq clip).mono ?_,⟨h.keep k fr',out⟩,fr.trans fr'⟩
  change A.cost z.a x + (7*z.n+3) + 21*z.n + 20 + (22*z.n+12) ≤ A.cost z.a x + 50*z.n + 35
  omega

def program : Block := .seq (Preconditioned.setup true) (Preconditioned.repeatUpdate (update A 1 21))

def point (i : ℕ) := z.box.iterate (A.action z.a) z.b z.rate z.x i
def solve := List.ofFn (point A z z.k)
def fees := ∑ i ∈ Finset.range z.k, (work A z (point A z i) + 3)
def budget := fees A z + 23
def limit := Preconditioned.correction A Box.bounds true (pack z) + z.n

/-- Callable on any memory starting with the input. The two scratch vectors
may contain arbitrary data. The encoded iterate is overwritten in place. -/
theorem call {w : ℕ} {s : D} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((enc A).encode z))
    (room : limit A z < 2^w) (count : z.k < 2^w) :
    ∃ t, ExecWithin w (program A) s t (fees A z+22) ∧
      slice 0 vectorEnc w (solve A z) t ∧
      Changes (pack z) (standard A Box.bounds true (pack z)) s t :=
  Update.run (reuse := true) (update_spec A z _) zero stored room count

theorem run {w : ℕ} (labels : (program A).size < 2^w)
    (room : limit A z < 2^w) (fit : InputFits w ((enc A).encode z)) :
    ∃ t, ExecutesSlice (M := real) w ((program A).program 0)
      (.initList (.inl 0) ((enc A).encode z)) (vectorEnc.encode (solve A z)) t ∧
      t ≤ budget A z := by
  have count : z.k < 2^w := of_decide_eq_true (fit.2 (.inl z.k) (by
    change Sum.inl z.k ∈ (Preconditioned.enc A Box.bounds).encode (pack z)
    rw [Preconditioned.layout]; simp [pack]))
  obtain ⟨_,⟨_,time,exec⟩,result,_⟩ := call A z (s := initial ((enc A).encode z))
    rfl (initial_slice _) room count
  exact ⟨_,result.halt exec labels,Nat.add_le_add_right time 1⟩

end
end MatrixAlgorithms.Projected
