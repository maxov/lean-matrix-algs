import Algorithms.Laplacian.Solve.Solver.Step

/-! Uniform search for a relative approximation. Neither the solution
representative nor any prepared solver data are included in the input. -/
namespace GraphAlgorithms.Solver
open MatrixAlgorithms MatrixAlgorithms.Kernel GraphAlgorithms.Iteration
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable (S : Solver) (z : Input) {w : ℕ} {s : D}

def valid := S.supports z.G ∧ ∃ v, z.G.lap *ᵥ v = z.x

def correct (y : List ℝ) := ∃ x : Vec z.n, y = List.ofFn x ∧
  ∀ v, z.G.lap *ᵥ v = z.x → z.G.seminorm (x-v) ≤ (1/2:ℝ)^z.k * z.G.seminorm v

def program : Block :=
  .seq S.init <| .seq (.loop (belowLength 17 16) S.body) finish

def time := S.prepTime z.G+4*z.n+30+z.k*(S.stepTime z+2)
def cost := S.prepTime z.G+z.n+1+z.k*(S.queryTime z.G+z.n+z.m+1)

theorem program_spec (ok : S.valid z) (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (enc.encode z)) (room : S.extent z < 2^w) (fits : z.k < 2^w) :
    ∃ t, ExecWithin w S.program s t (S.time z) ∧
      slice 21 vectorEnc w (List.ofFn (S.approx z.G z.x z.k)) t ∧
      Outside s t (out z) (1+3*z.n+S.scratch z.G) := by
  obtain ⟨supported,v,sol⟩ := ok
  obtain ⟨d,init,h⟩ := S.init_spec z supported zero stored room fits
  obtain ⟨e,run,inv⟩ := scan (body := S.body) (b := S.stepTime z) 17 16 fits
    (S.Inv z s w) (fun _ _ a => ⟨a.idx,a.count⟩) h
    (fun _ _ a hi => S.body_spec z supported v sol a hi)
  obtain ⟨t,last,ans,_,rest⟩ := finish_spec z inv.toFixed inv.current
  have off := offsets z
  exact ⟨_,(init.seq (run.seq last.within)).mono (by unfold time; omega),ans,
    fun j hj => (rest j (by omega)).trans (inv.rest j (by omega))⟩

theorem accurate (ok : S.supports z.G) : correct z (List.ofFn (S.approx z.G z.x z.k)) := by
  refine ⟨_,rfl,fun v sol => ?_⟩
  rw [← sol]
  exact S.error z.G ok v z.k

theorem refinement (ok : S.valid z) (pc : S.program.size < 2^w)
    (room : S.extent z < 2^w) (fit : InputFits w (enc.encode z)) :
    ∃ (x : Vec z.n) (t : ℕ), ExecutesSlice (M := real) w (S.program.program 21)
        (.initList (.inl 0) (enc.encode z)) (vectorEnc.encode (List.ofFn x)) t ∧
      t ≤ S.time z+1 ∧ ∀ v, z.G.lap *ᵥ v = z.x →
        z.G.seminorm (x-v) ≤ (1/2:ℝ)^z.k * z.G.seminorm v := by
  have count : z.k < 2^w := of_decide_eq_true (fit.2 (.inl z.k) (by rw [layout]; simp))
  obtain ⟨_,⟨_,le,run⟩,ans,_⟩ := S.program_spec z ok rfl (initial_slice _) room count
  obtain ⟨x,hx,error⟩ := S.accurate z ok.1
  rw [hx] at ans
  exact ⟨x,_,ans.halt run pc,by omega,error⟩

theorem runtime : S.time z+1 ≤ S.prepTime z.G+4*z.n+31+
    38*(z.k*(S.queryTime z.G+z.n+z.m+1)) := by
  have h : S.stepTime z+2 ≤ 38*(S.queryTime z.G+z.n+z.m+1) := by unfold stepTime; omega
  rw [Nat.mul_left_comm 38 z.k]
  unfold time
  have := Nat.mul_le_mul_left z.k h
  omega

theorem iterations_O (L : Filter Input) (nonempty : ∀ᶠ a in L, 0 < a.n) :
    Asymptotics.IsBigO L (fun a => ((a.k*(S.stepTime a+2) : ℕ) : ℝ))
      (fun a => ((a.k*(S.queryTime a.G+a.m+a.n) : ℕ) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (64 : ℝ)
  filter_upwards [nonempty] with a ha
  simp only [Real.norm_natCast]
  have h : S.stepTime a+2 ≤ 64*(S.queryTime a.G+a.m+a.n) := by unfold stepTime; omega
  have hk := Nat.mul_le_mul_left a.k h
  rw [Nat.mul_left_comm a.k 64] at hk
  exact_mod_cast hk

def entry : Rep real 24 Input := fun w a s =>
  MatrixAlgorithms.entry enc w a s ∧ S.extent a < 2^w

theorem solves : Solves S.program S.entry (slice 21 vectorEnc) S.valid correct S.time
    (fun s t => ∃ a, OutputsSlice s.mem 0 (enc.encode a) ∧
      Outside s t (out a) (1+3*a.n+S.scratch a.G)) := by
  rintro a ok
  refine ⟨_,S.accurate a ok.1,?_⟩
  rintro w _ ⟨⟨_,fit,rfl⟩,room⟩
  have count : a.k < 2^w := of_decide_eq_true (fit.2 (.inl a.k) (by rw [layout]; simp))
  obtain ⟨t,run,out,rest⟩ := S.program_spec a ok rfl (initial_slice _) room count
  exact ⟨_,run,out,a,initial_slice _,rest⟩

/-- The width must hold the solver's scratch even if its running time
does not pay to visit all of that memory. -/
theorem work : UniformSearchComputableInO enc vectorEnc S.valid correct S.cost id
    (fun a w => Cslib.WordRAM.logWidth (8+S.program.size) (S.extent a) ≤ w) := by
  apply S.solves.workAt (c := 38) (k := 8+S.program.size) (extent := S.extent)
    (lt_of_lt_of_le (show S.program.size < 2^S.program.size from Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega)))
    (by decide)
  · intro a w _ hw fit
    have width : Cslib.WordRAM.logWidth 8 (S.extent a) ≤ w :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right 8 S.program.size)).trans hw
    obtain ⟨wide,enough⟩ := space_of_width width
    exact ⟨⟨wide,fit,rfl⟩,by omega⟩
  · intro a _
    have := S.runtime a
    change S.time a+1 ≤ 38*S.cost a
    unfold cost
    omega

end
end GraphAlgorithms.Solver
