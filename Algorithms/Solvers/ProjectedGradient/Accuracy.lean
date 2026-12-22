import Algorithms.Solvers.ProjectedGradient.Iteration
import Algorithms.Solvers.ProjectedGradient.Schedule

/-!
# An accuracy-driven program

The only numerical parameters supplied are L and ε. The program reads both,
computes the diameter, sets the rate, counts out the iteration budget and runs
the vector loop. Feasibility and curvature enter only the error guarantee.
-/
namespace MatrixAlgorithms.Projected
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator
open Preconditioned (standard live)
noncomputable section

structure Problem (F : Shape) where
  n : ℕ
  a : F n n
  box : Box n
  x : Vec n
  b : Vec n
  L : ℝ
  ε : ℝ
  positive : 0 < L
  tolerance : 0 < ε

namespace Problem
variable {F : Shape} (A : Family F) (z : Problem F) {w : ℕ}

def raw : Input F := ⟨z.n,z.a,z.box,z.x,z.b,z.L,0⟩
def count := z.box.steps z.L z.ε
def planned : Input F := ⟨z.n,z.a,z.box,z.x,z.b,1/z.L,z.count⟩

/-- One zero word initializes the counter. The final field cell holds ε. -/
def encoding : ValueEncoding real (Problem F) :=
  (encProd (enc A) encReal).comap (fun z => (raw z,z.ε)) (by
    rintro ⟨n,a,C,x,b,L,e,h,g⟩ ⟨m,d,E,v,c,M,f,u,j⟩ eq
    simp only [raw,Prod.mk.injEq,Input.mk.injEq] at eq
    obtain ⟨⟨rfl,ha,hC,hx,hb,rfl,_⟩,rfl⟩ := eq
    rw [eq_of_heq ha,eq_of_heq hC,eq_of_heq hx,eq_of_heq hb])

def setup : Block := .seq (Preconditioned.setup true) schedule
def program : Block := .seq setup (Preconditioned.repeatUpdate (update A 1 21))
def solve := Projected.solve A z.planned
def budget := fees A z.planned + (10*z.n + 4*z.count + 39)

theorem setup_spec {s : D} (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 ((encoding A).encode z))
    (room : limit A z.planned < 2^w) (fit : z.count < 2^w) :
    ∃ t, ExecWithin w setup s t (10*z.n + 4*z.count + 36) ∧
      live A.toStorage Box.bounds.toStorage (pack z.planned) (standard A.toStorage Box.bounds.toStorage true (pack z.planned)) 0 w z.x t ∧
      t.mem = s.mem := by
  change OutputsSlice s.mem 0 ((enc A).encode z.raw ++ [.inr z.ε]) at data
  obtain ⟨inputs,tail⟩ := MatrixAlgorithms.split data
  rw [zero_add,outputsSlice_cons] at tail
  let a := pack z.raw
  let buf := standard A.toStorage Box.bounds.toStorage true a
  have size : ((enc A).encode z.raw).length = Preconditioned.extent A.toStorage Box.bounds.toStorage a :=
    Preconditioned.length A.toStorage Box.bounds.toStorage a
  rw [size] at tail
  obtain ⟨d,start,⟨h,x⟩,mem⟩ := Preconditioned.setup_spec A.toStorage Box.bounds.toStorage true a zero inputs room
    (Nat.two_pow_pos w)
  have sep := h.sep
  unfold Preconditioned.Separated at sep
  have enough := h.room
  have aux : buf.aux + z.box.cells.length < buf.image := sep.2.2.2.1
  have space : buf.image < 2^w := by
    dsimp only [buf] at *
    omega
  have eps : d.mem (Preconditioned.extent A.toStorage Box.bounds.toStorage a) = .inr z.ε :=
    (congrFun mem _).trans tail.1
  obtain ⟨t,run,rate,count,fr⟩ := schedule_spec z.box z.positive z.tolerance h.toHeader h.precond
    h.aux (aux.trans space) h.img eps space h.rate h.count fit
  have same := fr.mem_eq
  refine ⟨t,(start.within.seq run).mono ?_,⟨⟨⟨⟨?_,?_,?_⟩,rate,count,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,room,fit,h.sep,h.saveCur,h.saveImg⟩,?_⟩,same.trans mem⟩
  · change 20 + (10*z.n+4*z.count+16) ≤ _
    omega
  · exact (fr.reg 0 (by decide)).trans h.zero
  · exact (fr.reg 1 (by decide)).trans h.one
  · exact (fr.reg 14 (by decide)).trans h.rows
  · exact (fr.reg 17 (by decide)).trans h.idx
  · exact (fr.reg 18 (by decide)).trans h.mat
  · exact (fr.reg 19 (by decide)).trans h.precond
  · exact (fr.reg 20 (by decide)).trans h.rhs
  · exact (fr.reg 1 (by decide)).trans h.cur
  · exact (fr.reg 21 (by decide)).trans h.img
  · exact (fr.reg 22 (by decide)).trans h.res
  · exact (fr.reg 23 (by decide)).trans h.corr
  · exact (congrFun same _).trans h.len
  · exact fun i => (congrFun same _).trans (h.right i)
  · exact fun i hi => (congrFun same _).trans (h.data i hi)
  · exact fun i hi => (congrFun same _).trans (h.aux i hi)
  · exact fun i => (congrFun same _).trans (x i)

theorem call {s : D} (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 ((encoding A).encode z))
    (room : limit A z.planned < 2^w) (fit : z.count < 2^w) :
    ∃ t, ExecWithin w (program A) s t (budget A z - 1) ∧
      slice 0 vectorEnc w (solve A z) t ∧
      Preconditioned.Changes (pack z.planned) (standard A.toStorage Box.bounds.toStorage true (pack z.planned)) s t := by
  obtain ⟨d,start,h,mem⟩ := setup_spec A z zero data room fit
  obtain ⟨t,run,⟨last,out⟩,fr⟩ := Preconditioned.Update.repeat
    (update_spec A z.planned (standard A.toStorage Box.bounds.toStorage true (pack z.planned))) w z.x d h
  have enough : z.planned.n < 2^w := (Nat.le_add_left _ _).trans_lt last.room
  refine ⟨t,(start.seq run).mono ?_,vector_result last.zero (by omega) last.len out,
    ⟨by simp,fun j hj => (fr.mem _ hj).trans (congrFun mem _)⟩⟩
  change 10*z.n+4*z.count+36+(fees A z.planned+2) ≤ _
  unfold budget
  omega

/-- The two scratch vectors start after the tolerance cell. -/
theorem space : limit A z.planned = ((encoding A).encode z).length + 2*z.n := by
  change _ = ((Preconditioned.enc A.toStorage Box.bounds.toStorage).encode (pack z.raw) ++
    ([.inr z.ε] : Cells)).length + 2*z.n
  rw [List.length_append,Preconditioned.length,List.length_singleton]
  change Preconditioned.extent A.toStorage Box.bounds.toStorage (pack z.raw) + 1 + 0 + z.n + z.n = _
  omega

/-- Width accounts for addresses, runtime counters and program labels. -/
def volume := ((encoding A).encode z).length + 2*z.n + z.count + (program A).size
def width := Cslib.WordRAM.logWidth 8 (volume A z)

def Fits (w : ℕ) := width A z ≤ w ∧ InputFits w ((encoding A).encode z)

theorem fits_some_width : ∃ w, Fits A z w :=
  InputFits.exists_ge _ _

theorem run_at (labels : (program A).size < 2^w)
    (room : limit A z.planned < 2^w) (fits : z.count < 2^w) :
    ∃ t, ExecutesSlice (M := real) w ((program A).program 0)
      (.initList (.inl 0) ((encoding A).encode z)) (vectorEnc.encode (solve A z)) t ∧
      t ≤ budget A z := by
  obtain ⟨_,⟨_,time,exec⟩,out,_⟩ := call A z (w := w) (s := initial ((encoding A).encode z))
    rfl (initial_slice _) room fits
  exact ⟨_,out.halt exec labels,by unfold budget at *; omega⟩

theorem run (allowed : Fits A z w) :
    ∃ t, ExecutesSlice (M := real) w ((program A).program 0)
      (.initList (.inl 0) ((encoding A).encode z)) (vectorEnc.encode (solve A z)) t ∧
      t ≤ budget A z := by
  have enough := (space_of_width allowed.1).2
  unfold volume at enough
  exact run_at A z (by omega) (by rw [space]; omega) (by omega)

theorem uniform :
    UniformComputableInTime (encoding A) vectorEnc (solve A) (fun z _ => budget A z)
      (fun z w => width A z ≤ w) :=
  ⟨24,(program A).program 0,fun z _ =>
    ⟨fits_some_width A z,solve A z,rfl,fun _ wide fit => run A z ⟨wide,fit⟩⟩⟩

/-- Pay for queries on the actual trajectory. A uniform bound on all queries
also works, without any proof about which iterates can be visited. -/
theorem envelope {T : ℕ} (price : ∀ i < z.count, A.cost z.a (point A z.planned i) ≤ T) :
    budget A z ≤ 10*z.n+39 + z.count*(T+50*z.n+42) := by
  have sum : fees A z.planned ≤ z.count*(T+50*z.n+38) := by
    unfold fees
    rw [← Finset.card_range z.count,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := price i (Finset.mem_range.mp hi)
    change A.cost z.a (point A z.planned i) + 50*z.n + 35 + 3 ≤ _
    omega
  unfold budget
  rw [Nat.mul_add z.count _ 42]
  rw [Nat.mul_add z.count _ 38] at sum
  omega

theorem work (price : Problem F → ℕ) (upper : ∀ z x, A.cost z.a x ≤ price z) :
    UniformComputableInO (encoding A) vectorEnc (solve A)
      (fun z => z.n + 1 + z.count*(price z + z.n + 1)) id (fun z w => width A z ≤ w) := by
  refine ⟨_,uniform A,50,0,by decide,?_⟩
  intro z w _ _ _ _
  apply (envelope A z (T := price z) (fun _ _ => upper z _)).trans
  have h : price z + 50*z.n + 42 ≤ 50*(price z + z.n + 1) := by omega
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left z.count h) _).trans
  simp only [id,Nat.mul_left_comm z.count 50]
  omega

/-- Machine-level guarantee, with the same output and execution for all comparators. -/
def SolvesWithin (w steps : ℕ) :=
  ∃ (v : Vec z.n) (t : ℕ), ExecutesSlice (M := real) w ((program A).program 0)
      (.initList (.inl 0) ((encoding A).encode z)) (vectorEnc.encode (List.ofFn v)) t ∧
    t ≤ steps ∧ z.box.Feasible v ∧ ∀ y, z.box.Feasible y →
      Box.value (A.action z.a) z.b v ≤ Box.value (A.action z.a) z.b y + z.ε

theorem accurate (allowed : Fits A z w)
    (smooth : Box.Curvature (A.action z.a) z.L) (initial : z.box.Feasible z.x)
    {T : ℕ} (price : ∀ i < z.count, A.cost z.a (point A z.planned i) ≤ T) :
    SolvesWithin A z w (10*z.n+39 + z.count*(T+50*z.n+42)) := by
  obtain ⟨t,exec,bound⟩ := run A z allowed
  exact ⟨point A z.planned z.count,t,exec,bound.trans (envelope A z price),
    Box.accuracy z.b smooth initial z.tolerance le_rfl⟩

end Problem
end
end MatrixAlgorithms.Projected
