import Applications.Cut.Uniform.Reference.Numerical

/-! Threshold ties, signed tape codes and the checked solver deadline. -/
noncomputable section
namespace UniformCut.Checks
open GraphAlgorithms

example : RAMLib.bisect (fun i => decide (4 ≤ i)) 3 0 7 = 3 := by decide

private def parallel : Congestion.Network (Fin 2) (Fin 2) :=
  ⟨fun _ => 0,fun _ => 1,fun _ => 7,fun _ => by norm_num⟩

/-- Both parallel edges enter simultaneously. The strict component
contains only the seed, and the weak threshold connects both vertices. -/
example : parallel.bottleneck (List.finRange 2) 0 = (7,{0}) := by
  have h := parallel.bottleneck_spec (List.finRange 2) 0 List.mem_finRange
    (by simp) (by intro e; norm_num [parallel]) (by
      intro p same i hi j
      have edge : p 0 ↔ p 1 := same 0
      fin_cases i <;> fin_cases j <;> simp_all)
  let a := parallel.bottleneck (List.finRange 2) 0
  have seed : (0 : Fin 2) ∈ a.2 := (parallel.componentAbove_spec 0 a.1).1
  have outside : (1 : Fin 2) ∉ a.2 := by
    intro inside
    apply h.proper
    apply Finset.eq_univ_of_forall
    intro i
    fin_cases i
    · exact seed
    · exact inside
  refine Prod.ext (le_antisymm ?_ (h.upper 0 (fun eq => outside (eq.mp seed)))) ?_
  · by_contra bad
    have eq := h.connected (· = 0) (fun e le => (bad le).elim) 0 1
    exact (by decide : (1 : Fin 2) ≠ 0) (eq.mp rfl)
  · change a.2 = {0}
    ext i
    fin_cases i <;> simp [seed,outside]

example : Grid.unpack (r := 0) (Grid.pack 0 (-2)) = -2 := by decide
example : Grid.unpack (r := 0) (Grid.pack 0 2) = 2 := by decide
example : Grid.bitCount 2 1 3 5 = 24972 := by decide

set_option exponentiation.threshold 1024 in
example (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n^2) :
    RAM.solveDeadline n m ≤ (n+m)*Work.bits n^820 :=
  RAM.solveDeadline_le hn hm

example (n d c : ℕ) (hd : 1 ≤ d) :
    5 * (Work.bits n ^ d)^3 * (RAM.RateLoop.rounds n + 1) ≤ Retry.slots n d c :=
  RAM.PricedState.slots hd le_rfl c

example {n m N : ℕ} (hn : 2 ≤ n) (density : m ≤ n^2)
    (cap : N ≤ 5*(Work.bits n^Work.onlineExponent)^3) :
    RAM.solverReservation n m N ≤
      Retry.slots n Work.onlineExponent 5 * ((n+m)*Work.bits n^Work.onlineExponent) :=
  RAM.solverReservation_le hn density cap

open GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence MatrixAlgorithms

/-- A one-vertex shifted system with unit demand. The threshold is
exactly at the sufficient tolerance for three bits of refinement. -/
example (G : GraphAlgorithms.Graph 1 0) {w : ℕ}
    (wide : Machine.Stream.Wide 1 0 (logCopies 1 16) 3 16 w) :
    let r := logCopies 1 16
    (Machine.Stream.checkedJob (Machine.systemInput G 1 1 3) 1 r 16).Guarantee .bit w
      (Discrete.sourceTime 1 0 16 + Machine.Stream.fuel 1 0 r 16 3)
      (Machine.Stream.requests .bit 1 0 r 16) (1/4) (RAM.Accepted G 1 1 3 1) := by
  have box : SDD.Bounds (1 : Vec 1) G.weight 1 1 1 :=
    ⟨one_pos,one_pos,zero_le_one,fun _ => ⟨le_rfl,le_rfl⟩,fun e => Fin.elim0 e⟩
  rw [show (1:ℝ)/4 = 4/((16:ℕ):ℝ) by norm_num]
  exact RAM.binary_checked box (fun e => Fin.elim0 e) (by decide) (by decide)
    (C := 1) zero_le_one zero_le_one (by norm_num [SDD.tolerance,SDD.upper]) 1
    (by simp [Spectral.dot,CutCertificate.total_finRange]) wide

example (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n^2) :
    RAM.ticketTime n m + RAM.streamDeadline n m ≤ (n+m)*Work.bits n^Work.onlineExponent :=
  RAM.ticket_and_solve hn hm

open GraphAlgorithms.Refinement

example (x : ℝ) : acceptedVector 1 [.inl 1, .inr x, .inl 1] = some ![x] := by
  simpa [checkedEnc,MatrixAlgorithms.vectorEnc,Cslib.GenericRAM.Algebraic.encProd,
    Cslib.GenericRAM.Algebraic.encBool_encode,List.ofFn_succ] using acceptedVector_encode ![x]

example : acceptedVector 0 [.inl 0, .inl 0] = none := by
  simp [acceptedVector,checkedEnc,MatrixAlgorithms.vectorEnc,Cslib.GenericRAM.Algebraic.encProd,
    Cslib.GenericRAM.Algebraic.encBool_encode]

end UniformCut.Checks
