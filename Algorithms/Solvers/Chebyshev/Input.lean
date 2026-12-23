import Algorithms.Solvers.Chebyshev.Coefficients
import Algorithms.Solvers.Chebyshev.Displacement

/-!
# Input and loop invariant for preconditioned Chebyshev

The request reuses the preconditioned operator layout. Its rate slot
contains the lower endpoint. The reserved cell just before the operator
scratch holds the upper endpoint. One additional vector stores momentum.
-/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Kernel Operator Momentum

structure Input (F G : Shape) where
  n : ℕ
  a : F n n
  d : G n n
  x : Vec n
  b : Vec n
  lower : ℝ
  upper : ℝ
  k : ℕ

variable {F G : Shape} (A : Storage F) (B : Storage G) (z : Input F G)

def Input.problem (z : Input F G) : Preconditioned.Input F G :=
  ⟨z.n,z.a,z.d,z.x,z.b,z.lower,z.k⟩

def enc : ValueEncoding real (Input F G) :=
  (encProd (Preconditioned.enc A B) encReal).comap (fun z => (z.problem,z.upper)) (by
    rintro ⟨n,a,d,x,b,l,u,k⟩ ⟨m,e,g,y,f,r,v,j⟩ h
    simp only [Input.problem,Prod.mk.injEq,Preconditioned.Input.mk.injEq] at h
    obtain ⟨⟨rfl,ha,hd,hx,hb,rfl,rfl⟩,rfl⟩ := h
    rw [eq_of_heq ha,eq_of_heq hd,eq_of_heq hx,eq_of_heq hb])

theorem layout : (enc A B).encode z =
    (Preconditioned.enc A B).encode z.problem ++ [.inr z.upper] := rfl

def buffers := Preconditioned.standard A B true z.problem

def extent := Preconditioned.extent A B z.problem + 1

theorem length : ((enc A B).encode z).length = extent A B z := by
  rw [layout,List.length_append,Preconditioned.length]; rfl

theorem offsets :
    1 + z.n ≤ extent A B z ∧ (buffers A B z).image = extent A B z ∧
    (buffers A B z).correction = extent A B z + z.n := by
  have h := Preconditioned.offsets A B true z.problem
  change 1 + z.problem.n ≤ Preconditioned.image A B z.problem ∧ _
  exact ⟨by omega,rfl,rfl⟩

/-- Address of the first free cell after the reusable workspace. -/
def limit := extent A B z + 3*z.n

variable (A : Family F) (B : Family G) (z : Input F G)

def iterate (i : ℕ) := solve (A.action z.a) (B.action z.d) z.b z.x z.lower z.upper i
def direction (i : ℕ) := delta (A.action z.a) (B.action z.d) z.b z.x z.lower z.upper i

/-- The mathematical index can advance independently of the word counter.
The tolerance-driven loop leaves that counter at zero. -/
structure StateAt (buf : Preconditioned.Buffers) (i counter w : ℕ) (s : Machine) : Prop where
  fixed : Preconditioned.Fixed A B z.problem buf w counter (view s)
  room : buf.image + 3*z.n < 2^w
  weights : Weights z.lower z.upper i s
  vector : Holds (view s) (buf.out+1) (iterate A B z i)
  momentum : Holds (view s) (buf.image + z.n + z.n) (direction A B z i)

abbrev Snapshot := StateAt A B z (buffers A B z)

abbrev LiveState (i : ℕ) := Snapshot A B z i i

/-- At loop boundaries only the output and three temporary vectors may differ. -/
def writable : Set ℕ := Set.Ico 1 (1+z.n) ∪ Set.Ico (extent A B z) (limit A B z)

abbrev Changes : Machine → Machine → Prop :=
  Frame Set.univ (writable A B z)

def setup : Program :=
  .seq (lift (Preconditioned.setup true)) (.seq seed (lift clear))

theorem setup_spec {s : Machine} {w : ℕ} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((enc A B).encode z))
    (room : limit A B z < 2^w) (fits : z.k < 2^w) :
    ∃ t, Exec w setup s t (4*z.n+34) ∧ LiveState A B z 0 w t ∧
      Outside (view s) (view t) (extent A B z + z.n + z.n) z.n := by
  rw [layout] at stored
  obtain ⟨data,upper⟩ := MatrixAlgorithms.split (s := view s) stored
  rw [zero_add,Preconditioned.length,outputsSlice_cons] at upper
  obtain ⟨off,img,corr⟩ := offsets A.toStorage B.toStorage z
  unfold limit at room
  obtain ⟨a,run,⟨ha,xa⟩,mem⟩ := Preconditioned.setup_spec A.toStorage B.toStorage true
    z.problem (s := view s) zero data
    (by change (buffers A B z).correction + z.n < 2^w; omega) fits
  obtain ⟨d,first,eq,_⟩ := Registers.invoke (by decide : 24 ≤ 29) run
  change view d = a at eq
  subst a
  have ip : d.regs 21 = .inl (Preconditioned.extent A B z.problem + 1) := ha.img
  obtain ⟨e,init,h0,k,em⟩ := seed_spec (m := z.lower) (M := z.upper) ha.one ip ha.rate
    ((congrFun mem _).trans upper.1) (by change extent A B z < 2^w; omega)
  have he := ha.retain k fun j _ => congrFun em j
  have ptr : (view e).regs 23 = .inl (extent A B z + z.n) := he.corr
  obtain ⟨f,fill,kept,v,rest⟩ := clear_spec (n := z.n) he.toHeader ptr
    (by omega : extent A B z + z.n + z.n + z.n < 2^w)
  obtain ⟨t,last,id,save⟩ := Registers.invoke (by decide : 24 ≤ 29) fill
  change view t = f at id
  subst f
  rw [show 4*z.n+34 = 20+(9+(4*z.n+5)) by omega]
  refine ⟨t,first.seq (init.seq last),⟨he.retain kept ?_,room,h0.keep save,?_,?_⟩,?_⟩
  · intro j hj
    change _ ∧ j < extent A B z at hj
    exact rest _ (by omega)
  · intro j
    exact (rest (1+j.val) (by omega)).trans ((congrFun em _).trans (xa j))
  · rw [direction,delta_zero]
    exact v
  intro j hj
  exact (rest j hj).trans ((congrFun em _).trans (congrFun mem _))

end MatrixAlgorithms.Chebyshev.RAM
