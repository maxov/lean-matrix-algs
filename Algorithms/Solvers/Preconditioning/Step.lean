import Algorithms.Solvers.Preconditioning.Input
import Algorithms.Matrix.Vector.Pointwise
import Algorithms.Matrix.Vector.Axpy

/-! A step calls A, subtracts from b, calls B, and updates x in place.
The residual may replace the image because subtraction consumes each
input before overwriting it. -/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
noncomputable section

variable {F G : Shape} (A : Storage F) (B : Storage G) (z : Input F G) (buf : Buffers)

def writable : Set ℕ :=
  Set.Ico (buf.out+1) (buf.out+1+z.n) ∪ Set.Ico buf.image (buf.correction+z.n)

abbrev Changes : D → D → Prop := Frame Set.univ (writable z buf)

variable {A B z buf} {s t : D} {w i p : ℕ}

/-- Persistent inputs precede the image. Additional scratch may follow
the correction, for instance a displacement for accelerated iteration. -/
theorem Fixed.retain (h : Fixed A B z buf w i s) (k : Preserves s t)
    (fr : ∀ j, (j ≤ buf.out ∨ buf.out+1+z.n ≤ j) ∧ j < buf.image → t.mem j = s.mem j) :
    Fixed A B z buf w i t := by
  have := h.sep
  unfold Separated at this
  refine ⟨⟨h.toHeader.keep k,(k 15 (by decide)).trans h.rate,(k 16 (by decide)).trans h.count,
    (k 17 (by decide)).trans h.idx,(k 18 (by decide)).trans h.mat,
    (k 19 (by decide)).trans h.precond,(k 20 (by decide)).trans h.rhs,
    (k _ h.saveCur.1).trans h.cur,(k _ h.saveImg.1).trans h.img,(k 22 (by decide)).trans h.res,
    (k 23 (by decide)).trans h.corr⟩,(fr _ ?_).trans h.len,
    fun j => (fr _ ?_).trans (h.right j),keepSlice h.data (fun j hj => fr _ ?_),
    keepSlice h.aux (fun j hj => fr _ ?_),h.room,h.fits,h.sep,h.saveCur,h.saveImg⟩ <;>
    omega

theorem Fixed.keep (h : Fixed A B z buf w i s) (k : Preserves s t)
    (fr : Changes z buf s t) : Fixed A B z buf w i t :=
  h.retain k fun _ hj => fr.mem _ (by simp [writable]; omega)

theorem writes_frame (rest : Outside s t p z.n)
    (ok : p = buf.out+1 ∨ (buf.image ≤ p ∧ p ≤ buf.correction)) :
    Changes z buf s t := by
  refine ⟨by simp,?_⟩
  intro j hj
  simp [writable] at hj
  exact rest _ (by omega)

theorem saveRegs (h : Keep s t) : Preserves s t := by
  intro j hj
  exact h j ((by decide : ∀ l : Reg, Live l → Protected l) j hj)

def difference (img : Reg) : Block :=
  .seq (point 14 img 22) (update (.seq (pair 20) (.op (.alu .sub 8 ![8,9]))))

theorem difference_spec (h : Fixed A B z buf w i s) {v : Vec z.n}
    (hv : Holds s buf.image v) :
    ∃ t, ExecWithin w (difference buf.imgReg) s t (10*z.n+6) ∧
      Holds t buf.residual (z.b-v) ∧ Preserves s t ∧
      Outside s t buf.residual z.n := by
  have off := h.sep
  unfold Separated at off
  have room := h.room
  obtain ⟨d,start,bounds,r,l,k,mem⟩ := point_spec h.toHeader h.rows h.img h.res
    h.saveImg.1 (by decide) (by omega : z.n < 2^w) (by omega) (by omega)
  obtain ⟨t,run,_,out,keep,rest⟩ := zip_spec (x := z.b) (y := v) subtract bounds
    ((k 20 (by decide)).trans h.rhs) r l (by decide)
    (by omega : buf.residual + z.n ≤ 2^w) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun j => (congrFun mem _).trans (h.right j))
    (fun j => (congrFun mem _).trans (hv j))
  exact ⟨_,(start.seq run).within.mono (by omega),out,k.trans (saveRegs keep),
    fun j hj => (rest j hj).trans (congrFun mem _)⟩

def updateX (cur : Reg) : Block := .seq (point 14 23 cur) axpy

theorem updateX_spec (h : Fixed A B z buf w i s) {x v : Vec z.n}
    (hx : Holds s (buf.out+1) x) (hv : Holds s buf.correction v) :
    ∃ t, ExecWithin w (updateX buf.curReg) s t (11*z.n+6) ∧
      Holds t (buf.out+1) (x+z.rate • v) ∧ Preserves s t ∧ Outside s t (buf.out+1) z.n := by
  have off := h.sep
  unfold Separated at off
  have room := h.room
  obtain ⟨d,start,bounds,r,l,k,mem⟩ := point_spec h.toHeader h.rows h.corr h.cur
    (by decide) h.saveCur.1 (by omega : z.n < 2^w) (by omega) (by omega)
  obtain ⟨t,run,_,out,keep,rest⟩ := axpy_spec (x := x) (y := v) bounds l r
    ((k 15 (by decide)).trans h.rate) (by omega : z.n < 2^w)
    (by omega) room.le (by omega) (fun j => (congrFun mem _).trans (hx j))
    (fun j => (congrFun mem _).trans (hv j))
  exact ⟨_,(start.seq run).within.mono (by omega),out,k.trans (saveRegs keep),
    fun j hj => (rest j hj).trans (congrFun mem _)⟩

variable (A : Family F) (B : Family G) (z : Input F G) (buf : Buffers)

def step (x : Vec z.n) := x + z.rate • B.action z.d (z.b - A.action z.a x)
def work (x : Vec z.n) := A.cost z.a x + B.cost z.d (z.b - A.action z.a x) + 21*z.n+20

def applyA (cur img : Reg) := invoke A.code 14 18 cur img
def applyB := invoke B.code 14 19 22 23
def iteration (cur img : Reg) : Block :=
  .seq (applyA A cur img) (.seq (difference img) (.seq (applyB B) (updateX cur)))

/-- One actual execution at each of the two call sites. These four pieces
are linked without moving the residual or the completed iterate. -/
def Calls (w : ℕ) (x : Vec z.n) (s t : D) : Prop :=
  ∃ d e f, ExecWithin w (applyA A buf.curReg buf.imgReg) s d (4+A.cost z.a x) ∧
    ExecWithin w (difference buf.imgReg) d e (10*z.n+6) ∧
    ExecWithin w (applyB B) e f (4+B.cost z.d (z.b - A.action z.a x)) ∧
    ExecWithin w (updateX buf.curReg) f t (11*z.n+6)

/-- Shared part of a Richardson or Chebyshev update. Keep the current
iterate available alongside the computed preconditioned residual. -/
theorem residual_calls {x : Vec z.n} (start : live A B z buf i w x s) :
    ∃ d e f, ExecWithin w (applyA A buf.curReg buf.imgReg) s d (4+A.cost z.a x) ∧
      ExecWithin w (difference buf.imgReg) d e (10*z.n+6) ∧
      ExecWithin w (applyB B) e f (4+B.cost z.d (z.b - A.action z.a x)) ∧
      live A B z buf i w x f ∧ Holds f buf.correction (B.action z.d (z.b - A.action z.a x)) ∧
      Changes z buf s f := by
  obtain ⟨h,hx⟩ := start
  have off := h.sep
  unfold Separated at off
  have room := h.room
  obtain ⟨d,runA,_,v,keepA,restA⟩ := Implements.invoke_spec (A.correct z.a)
    h.toHeader h.rows h.mat h.cur h.img (by decide) h.saveCur.1 h.saveImg.1
    (show Space w z.n z.n _ _ _ _ from ⟨by omega,by omega,by omega⟩) h.data hx
  have frA : Changes z buf s d := writes_frame restA (by omega)
  have hd := h.keep keepA frA
  obtain ⟨e,sub,r,keepD,restD⟩ := difference_spec hd v
  have frD : Changes z buf d e := writes_frame restD (by omega)
  have he := hd.keep keepD frD
  obtain ⟨f,runB,_,c,keepB,restB⟩ := Implements.invoke_spec (B.correct z.d)
    he.toHeader he.rows he.precond he.res he.corr (by decide) (by decide) (by decide)
    (show Space w z.n z.n _ _ _ _ from ⟨by omega,by omega,room⟩) he.aux r
  have frB : Changes z buf e f := writes_frame restB (by omega)
  have hf := he.keep keepB frB
  have current : Holds f (buf.out+1) x := fun j =>
    (restB _ (by omega)).trans ((restD _ (by omega)).trans ((restA _ (by omega)).trans (hx j)))
  exact ⟨d,e,f,runA,sub,runB,⟨hf,current⟩,c,frA.trans (frD.trans frB)⟩

theorem calls {x : Vec z.n} (start : live A B z buf i w x s) :
    ∃ t, Calls A B z buf w x s t ∧ live A B z buf i w (step A B z x) t ∧
      Changes z buf s t := by
  obtain ⟨d,e,f,runA,sub,runB,⟨hf,current⟩,c,fr⟩ := residual_calls A B z buf start
  obtain ⟨t,last,out,k,rest⟩ := updateX_spec hf current c
  have final : Changes z buf f t := writes_frame rest (.inl rfl)
  exact ⟨t,⟨d,e,f,runA,sub,runB,last⟩,⟨hf.keep k final,out⟩,fr.trans final⟩

theorem Calls.exec {x : Vec z.n} (sites : Calls A B z buf w x s t) :
    ExecWithin w (iteration A B buf.curReg buf.imgReg) s t (work A B z x) := by
  obtain ⟨_,_,_,a,r,b,u⟩ := sites
  exact (a.seq (r.seq (b.seq u))).mono (by unfold work; omega)

end
end MatrixAlgorithms.Preconditioned
