import MatrixAlgorithms.PlanStep

/-! A solver parameterized by two arbitrary operator plans. Each is a fixed
program for all problem sizes. Setup reads the input lengths, then the same
temporary space is reused across both calls and across all iterations. -/
namespace MatrixAlgorithms.Solver
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
open Preconditioned (Input)
noncomputable section

variable {F G : Shape} (A : Plan F) (B : Plan G) (z : Input F G) {w : ℕ}

def iterate := richardson (A.action z.a) (B.action z.d) z.b z.x z.rate
def solve := List.ofFn (iterate A B z z.k)
def fees := ∑ i ∈ Finset.range z.k, (price A B z (iterate A B z i) + 3)
def budget := fees A B z + 23

def body : Block := .seq (update A B) (.op (.alu .wordAdd 17 ![17,1]))
def loop : Block := .loop (belowLength 17 16) (body A B)
def program : Block := .seq (Preconditioned.setup true) (loop A B)

theorem body_spec (i : ℕ) (hi : i < z.k) :
    Realizes (body A B) (live A B z i) (live A B z (i+1)) (step A B z)
      (fun x => price A B z x+1) (Changes A B z) := by
  intro w x s hs
  obtain ⟨d,run,⟨h,out⟩,fr⟩ := update_spec A B z i w x s hs
  have inc := exec_wordAdd (dst := 17) h.idx h.one (Nat.lt_of_le_of_lt hi h.fits)
  exact ⟨_,run.seq inc.within,
    ⟨⟨⟨⟨⟨h.zero,h.one,h.rows⟩,h.rate,h.count,rfl,h.mat,h.precond,h.rhs,h.cur,h.img,h.res,h.corr⟩,
      h.len,h.right,h.data,h.aux,h.room,h.fits,h.sep,h.saveCur,h.saveImg⟩,h.temp,h.fit⟩,out⟩,
    ⟨by simp,fr.mem⟩⟩

theorem loop_spec :
    Realizes (loop A B) (live A B z 0) (live A B z z.k)
      ((step A B z)^[z.k])
      (fun x => (∑ i ∈ Finset.range z.k, (price A B z ((step A B z)^[i] x) + 3)) + 2)
      (Changes A B z) := by
  simpa only [List.foldl_const,List.length_range] using!
    Realizes.foldRange (c := belowLength 17 16) (m := z.k)
      (live A B z) (fun x _ => step A B z x) (fun _ x => price A B z x+1)
      (fun _ _ _ _ le h => belowLength_eval h.1.fits le h.1.idx h.1.count)
      (body_spec A B z) Frame.refl (fun _ _ _ u v => u.trans v)

theorem length : ((encoding A B).encode z).length = tail A B z+1 := by
  change ((Preconditioned.enc A.toStorage B.toStorage).encode z ++
    ([.inl (capacity A B z)] : Cells)).length = _
  rw [List.length_append,Preconditioned.length]
  rfl

theorem call {s : D} (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 ((encoding A B).encode z))
    (room : limit A B z < 2^w) (count : z.k < 2^w) :
    ∃ t, ExecWithin w (program A B) s t (fees A B z+22) ∧
      slice 0 vectorEnc w (solve A B z) t ∧ Changes A B z s t := by
  change OutputsSlice s.mem 0 ((Preconditioned.enc A.toStorage B.toStorage).encode z ++
    [.inl (capacity A B z)]) at data
  obtain ⟨inputs,ending⟩ := MatrixAlgorithms.split data
  rw [zero_add,Preconditioned.length,outputsSlice_cons] at ending
  have space : Preconditioned.correction A.toStorage B.toStorage true z + z.n < 2^w := by
    change tail A B z + 1 + 0 + z.n + z.n < _
    unfold limit at room
    omega
  obtain ⟨d,start,⟨h,x⟩,mem⟩ := Preconditioned.setup_spec A.toStorage B.toStorage true z
    zero inputs space count
  obtain ⟨t,run,⟨last,out⟩,fr⟩ := loop_spec A B z w z.x d
    ⟨⟨h,(congrFun mem _).trans ending.1,room⟩,x⟩
  refine ⟨t,(start.within.seq run).mono ?_,vector_result last.zero (by omega) last.len out,
    ⟨by simp,fun j hj => (fr.mem _ hj).trans (congrFun mem _)⟩⟩
  change 20+(fees A B z+2) ≤ _
  omega

def width := Cslib.WordRAM.logWidth 8 (limit A B z + z.k + (program A B).size)
def Fits (w : ℕ) := width A B z ≤ w ∧ InputFits w ((encoding A B).encode z)

theorem exists_width : ∃ w, Fits A B z w := InputFits.exists_ge _ _

def ReturnsWithin (w cost : ℕ) :=
  ∃ t, ExecutesSlice (M := real) w ((program A B).program 0)
    (.initList (.inl 0) ((encoding A B).encode z)) (vectorEnc.encode (solve A B z)) t ∧ t ≤ cost

theorem run_at (labels : (program A B).size < 2^w) (room : limit A B z < 2^w)
    (count : z.k < 2^w) : ReturnsWithin A B z w (budget A B z) := by
  obtain ⟨_,⟨_,time,exec⟩,out,_⟩ := call A B z (w := w)
    (s := initial ((encoding A B).encode z)) rfl (initial_slice _) room count
  exact ⟨_,out.halt exec labels,Nat.add_le_add_right time 1⟩

theorem run (fit : Fits A B z w) : ReturnsWithin A B z w (budget A B z) := by
  have size := (space_of_width fit.1).2
  exact run_at A B z (by omega) (by omega) (by omega)

theorem uniform :
    UniformComputableInTime (encoding A B) vectorEnc (solve A B)
      (fun z _ => budget A B z) (fun z w => width A B z ≤ w) :=
  ⟨24,(program A B).program 0,fun z _ =>
    ⟨exists_width A B z,solve A B z,rfl,fun _ wide fit => run A B z ⟨wide,fit⟩⟩⟩

/-- Bound queries only where they occur. -/
theorem envelope {T U : ℕ} (ha : ∀ i < z.k, A.cost z.a (iterate A B z i) ≤ T)
    (hb : ∀ i < z.k, B.cost z.d (z.b-A.action z.a (iterate A B z i)) ≤ U) :
    budget A B z ≤ z.k*(T+U+21*z.n+33)+23 := by
  apply Nat.add_le_add_right
  unfold fees
  rw [← Finset.card_range z.k,← smul_eq_mul,← Finset.sum_const,Finset.card_range]
  apply Finset.sum_le_sum
  intro i hi
  have := ha i (Finset.mem_range.mp hi)
  have := hb i (Finset.mem_range.mp hi)
  unfold price
  omega

theorem solve_time (fit : Fits A B z w) {T U : ℕ} (ha : ∀ x, A.cost z.a x ≤ T)
    (hb : ∀ x, B.cost z.d x ≤ U) :
    ReturnsWithin A B z w (z.k*(T+U+21*z.n+33)+23) := by
  obtain ⟨t,exec,le⟩ := run A B z fit
  exact ⟨t,exec,le.trans (envelope A B z (fun _ _ => ha _) (fun _ _ => hb _))⟩

theorem solve_work (T U : Input F G → ℕ) (ha : ∀ z x, A.cost z.a x ≤ T z)
    (hb : ∀ z x, B.cost z.d x ≤ U z) :
    UniformComputableInO (encoding A B) vectorEnc (solve A B)
      (fun z => z.k*(T z + U z + z.n + 1) + 1) id (fun z w => width A B z ≤ w) := by
  refine ⟨_,uniform A B,33,0,by decide,?_⟩
  intro z w _ _ _ _
  apply (envelope A B z (fun _ _ => ha z _) (fun _ _ => hb z _)).trans
  have h : T z + U z + 21*z.n + 33 ≤ 33*(T z + U z + z.n + 1) := by omega
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left z.k h) 23).trans
  rw [Nat.mul_left_comm z.k 33]
  simp only [id]
  omega

end
end MatrixAlgorithms.Solver
