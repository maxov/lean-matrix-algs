import Algorithms.Solvers.ConjugateGradient.Vectors
import Algorithms.Solvers.ConjugateGradient.Theory.Orthogonality

/-!
# Three-vector workspace for conjugate gradient

The first two scratch vectors store the search direction and residual.
The last starts as the preconditioned residual. It can be reused for the
matrix image as soon as the direction has been updated.
-/
noncomputable section
namespace MatrixAlgorithms.ConjugateGradient.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator

structure Input (F G : Shape) where
  n : ℕ
  a : F n n
  d : G n n
  x : Vec n
  b : Vec n
  k : ℕ

variable {F G : Shape} (A : Storage F) (B : Storage G) (z : Input F G)

def Input.request (z : Input F G) (g : ℝ) : Preconditioned.Input F G :=
  ⟨z.n,z.a,z.d,z.x,z.b,g,z.k⟩

def enc : ValueEncoding real (Input F G) :=
  (Preconditioned.enc A B).comap (fun z => z.request 0) (by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ eq
    cases eq
    rfl)

def buf := Preconditioned.standard A B false (z.request 0)
def limit := (buf A B z).correction + z.n

theorem offsets :
    1 + z.n ≤ (buf A B z).image ∧
    (buf A B z).image + z.n = (buf A B z).residual ∧
    (buf A B z).residual + z.n = (buf A B z).correction ∧
    (buf A B z).image = ((enc A B).encode z).length + 1 := by
  have h := Preconditioned.standard_separated A B false (z.request 0)
  refine ⟨h.1, rfl, rfl, ?_⟩
  change _ = ((Preconditioned.enc A B).encode (z.request 0)).length + 1
  rw [Preconditioned.length]
  rfl

abbrev Fixed (w i : ℕ) (g : ℝ) :=
  Preconditioned.Fixed A B (z.request g) (buf A B z) w i

abbrev Changes := Preconditioned.Changes (z.request 0) (buf A B z)

structure Resident (w i : ℕ) (v : State ℝ (Vec z.n)) (s : D) : Prop where
  fixed : Fixed A B z w i v.prev s
  vector : Holds s 1 v.x
  residual : Holds s (buf A B z).residual v.r
  search : Holds s (buf A B z).image v.p

variable {A B z} {w i : ℕ} {g : ℝ} {s : D}

theorem update_gain (h : Fixed A B z w i g s) (a : ℝ) :
    Fixed A B z w i a (s.set 15 (.inr a)) :=
  ⟨⟨⟨h.zero,h.one,h.rows⟩,rfl,h.count,h.idx,h.mat,h.precond,h.rhs,h.cur,h.img,h.res,h.corr⟩,
    h.len,h.right,h.data,h.aux,h.room,h.fits,h.sep,h.saveCur,h.saveImg⟩

theorem increment (h : Fixed A B z w i g s) :
    Fixed A B z w (i+1) g (s.set 17 (.inl (i+1))) :=
  ⟨⟨⟨h.zero,h.one,h.rows⟩,h.rate,h.count,rfl,h.mat,h.precond,h.rhs,h.cur,h.img,h.res,h.corr⟩,
    h.len,h.right,h.data,h.aux,h.room,h.fits,h.sep,h.saveCur,h.saveImg⟩

variable (A : Family F) (B : Family G) (z : Input F G)

def current (i : ℕ) := iterate dotProduct (A.action z.a) (B.action z.d) z.b z.x i

def setup : Block :=
  .seq (Preconditioned.setup false) <| .seq (Preconditioned.applyA A 1 21) <|
    .seq (Preconditioned.difference 21) (invoke (copy 5) 14 18 1 21)

def startCost := A.cost z.a z.x + 17*z.n + 37

theorem setup_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((enc A B).encode z))
    (room : limit A B z < 2^w) (fits : z.k < 2^w) :
    ∃ t, ExecWithin w (setup A) s t (startCost A z) ∧
      Resident A B z w 0 (current A B z 0) t := by
  obtain ⟨d,read,⟨h,hx⟩,_⟩ := Preconditioned.setup_spec A.toStorage B.toStorage false (z.request 0) zero
    stored room fits
  change Fixed A B z w 0 0 d at h
  change Holds d 1 z.x at hx
  obtain ⟨off,img,res,_⟩ := offsets A.toStorage B.toStorage z
  unfold limit at room
  have sep : (buf A B z).mat + (A.cells z.a).length < (buf A B z).image := h.sep.2.2.1
  obtain ⟨e,run,_,ax,keep,rest⟩ := Implements.invoke_spec (A.correct z.a)
    h.toHeader h.rows h.mat h.cur h.img (by decide) h.saveCur.1 h.saveImg.1
    (show Space w z.n z.n _ 1 _ _ from ⟨sep,off,by omega⟩) h.data hx
  have he := h.keep keep (Preconditioned.writes_frame rest (.inr ⟨le_rfl,by omega⟩))
  obtain ⟨f,sub,r,kept,past⟩ := Preconditioned.difference_spec he ax
  have hf := he.keep kept (Preconditioned.writes_frame past (.inr ⟨by omega,by omega⟩))
  have prev : Holds f 1 z.x := fun j =>
    (past _ (by omega)).trans ((rest _ (by omega)).trans (hx j))
  obtain ⟨t,mov,_,p,preserve,mem⟩ := Implements.invoke_spec (identity z.n)
    hf.toHeader hf.rows hf.mat hf.cur hf.img (by decide) h.saveCur.1 h.saveImg.1
    (show Space w z.n z.n (buf A B z).mat 1 _ [] from ⟨by simp; omega,off,by omega⟩)
    (by simp [OutputsSlice]) prev
  have ht := hf.keep preserve (Preconditioned.writes_frame mem (.inr ⟨le_rfl,by omega⟩))
  refine ⟨t,(read.within.seq (run.seq (sub.seq mov))).mono ?_,?_,?_,?_,p⟩
  · change _ + (_ + (10*z.n + 6 + (4 + (7*z.n+3)))) ≤ _
    unfold startCost
    omega
  · exact ht
  · exact fun j => (mem _ (by omega)).trans (prev j)
  exact fun j => (mem _ (by omega)).trans (r j)

end MatrixAlgorithms.ConjugateGradient.RAM
