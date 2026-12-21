import MatrixAlgorithms.PairReduction
import RAMLib.Algebraic.Routine

/-! Composable binary passes. Setup and output conversion occur once for
the whole chain. Each pointwise pass updates x and preserves y. -/
namespace MatrixAlgorithms.Pipeline
open MatrixAlgorithms.Vector Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {f g : ℝ → ℝ → ℝ}

def inputs : Rep real 24 PairInput := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (pairEnc.encode a) ∧
    8 ≤ w ∧ (pairEnc.encode a).length ≤ 2^w

def source : Routine.Source inputs :=
  ⟨pairEnc,fun _ => 8,fun _ _ hw fit => ⟨rfl,initial_slice _,hw,fit.1⟩⟩

def load : Routine inputs pairReady id where
  code := pairSetup
  cost _ := 5
  effect := Frame Set.univ ∅
  call := by
    rintro w a s ⟨zero,h,wide,size⟩
    obtain ⟨t,run,out,mem⟩ := pair_setup (a := a) zero h wide size
    exact ⟨t,run.within,out,⟨by simp,fun j _ => congrFun mem j⟩⟩

def replace (f : ℝ → ℝ → ℝ) (a : PairInput) : PairInput :=
  ⟨a.n,fun i => f (a.x i) (a.y i),a.y⟩

def map (e : Scalar f) : Routine pairReady pairReady (replace f) where
  code := update (.seq (pair 4) e.code)
  cost a := (e.cost+9)*a.n+3
  effect := vectorFrame
  call := by
    rintro w a s ⟨hs,right,y,room⟩
    have := hs.room
    obtain ⟨t,run,_,data,keep,rest⟩ := zip_spec e.correct hs.toBounds hs.left right hs.left
      (by decide) (by omega : 1+a.n ≤ 2^w) (by omega) (by omega) room (by omega) (by omega) hs.values y
    refine ⟨_,run.within.mono ?_,⟨⟨⟨(keep 1 (by decide)).trans hs.one,(keep 2 (by decide)).trans hs.len⟩,
      (keep 0 (by decide)).trans hs.zero,(keep 4 (by decide)).trans hs.left,
      (rest 0 (by omega)).trans hs.length,data,hs.room⟩,(keep 5 (by decide)).trans right,
      fun i => (rest (a.n+2+i.val) (by omega)).trans (y i),room⟩,?_⟩
    · dsimp only
      rw [show 4+e.cost+3+2 = e.cost+9 by omega,Nat.mul_comm a.n]
      omega
    intro n hn
    have eq := Sum.inl.inj (hn.symm.trans hs.length)
    rw [eq]
    exact rest

def collect (e : Scalar f) : Routine pairReady (scalarRegs 0 11) (sumPairs f) where
  code := e.call
  cost a := (e.cost+8)*a.n+4
  effect := Frame Set.univ ∅
  call := by
    rintro w a s ⟨hs,right,y,room⟩
    have := hs.room
    obtain ⟨t,run,val,keep,mem⟩ := e.sum_call (a := a) hs.toBounds hs.left right
      (by omega : a.n < 2^w) (by omega) room hs.values y
    exact ⟨t,run,⟨(keep 0 (by decide)).trans hs.zero,val⟩,⟨by simp,fun j _ => congrFun mem j⟩⟩

def save : Routine (M := real) (r := 24) (scalarRegs 0 11) (slice 0 encReal) id :=
  (storeScalar 0 11).routine

def target : Routine.Target (r := 24) (slice 0 encReal) :=
  Routine.returned 0 encReal

/-- The client supplies just the two scalar operations. -/
def mapSum (p : Scalar f) (q : Scalar g) :=
  ((load.andThen (map p)).andThen (collect q)).andThen save

theorem time (p : Scalar f) (q : Scalar g) (a : PairInput) :
    (mapSum p q).cost a + 1 = (p.cost+q.cost+17)*a.n+14 := by
  change 5+((p.cost+9)*a.n+3)+((q.cost+8)*a.n+4)+1+1 = _
  simp only [Nat.add_mul]
  omega

theorem work (p : Scalar f) (q : Scalar g) :
    UniformComputableInO pairEnc encReal (fun a => sumPairs g (replace f a)) PairInput.n (· + 1)
      (fun a w => (mapSum p q).width source a ≤ w) := by
  apply (mapSum p q).work source target (c := p.cost+q.cost+17) (by omega)
  intro a
  rw [time,Nat.mul_add,Nat.mul_one]
  omega

/-- Fusion retains the right operand across both scalar calculations. -/
theorem fusion (p : Scalar f) (q : Scalar g) (a : PairInput) :
    sumPairs (fun x y => g (f x y) y) a = sumPairs g (replace f a) ∧
      (p.bind q).steps a.n + (9*a.n+3) = (mapSum p q).cost a + 1 := by
  refine ⟨rfl,?_⟩
  rw [time]
  simp only [Scalar.steps,Scalar.bind,Nat.add_mul]
  omega

end
end MatrixAlgorithms.Pipeline
