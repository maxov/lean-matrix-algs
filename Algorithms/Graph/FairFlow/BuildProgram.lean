import Algorithms.Graph.FairFlow.BuildSigned
import Algorithms.Graph.FairFlow.BuildLoaded

/-! Prepare the shared signed test matrix and the seed costs, then run the whole solver without copying the prepared pages or restarting the machine. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

open COO Indexed.Boundary
variable {J : Type} [Fintype J] {o : Layered C J}

variable [DecidableEq E] {B : ℕ}

def buildSolver : Workspace.Program := .seq buildForest (.seq makeSeed (.seq makeSigned buildTests))

def assemble : Workspace.Program := .seq buildSolver fairBody

def layoutProgram : Workspace.Program := .seq Workspace.load assemble

set_option maxRecDepth 8192 in
theorem layoutProgram_size : layoutProgram.size < 2^14 := by decide +kernel

def LayoutRun (G : Network V E) (C : I → Finset V) (o : Layered C J)
    (N B w T L M : ℕ) (u v : V) (δ c : ℝ) :=
  let xs := layoutInput G C o N T L M u v δ c
  let s := State.initList (M := real) (r := 24+64) (.inl 0) xs
  let out := reportEnc.encode (result G u v c (G.fairSolve C u v T L M δ))
  let cost := G.buildCost C B + G.fairCost C T L M
  InputFits (w+6) xs ∧ xs.length ≤ 100*N ∧
    (∃ j, ExecutesSlice (w+6) (layoutProgram.program 4) s out j ∧ j ≤ cost) ∧
    cost ≤ (buildRate B+solverRate w T L M)*N ∧
    ∀ fuel, Clock.Space (w+6) (layoutProgram.program 4) fuel s ((buildRate B+(6400+76*w))*N)

omit [DecidableEq E] in
theorem buildSolver_spec {c : ℝ} (dim : G.Dimensions C N) (depth : Fintype.card J ≤ B+2)
    (ne : u ≠ v) (ready : Workspace.Ready w (stride N) s)
    (regs : get s = registers (stride N) (layoutArgs G C o N T L M u δ c))
    (data : Resident G C o u v (stride N) s) :
    ∃ t, ExecWithin w buildSolver s t (G.buildCost C B) ∧
      Instance G C T L M w (stride N) u v δ t ∧ get t 44 = .inr c ∧
      get t = get s ∧ Packed (stride N) t 1 (ownerCells C u o) ∧
      ∀ j, 64+32*stride N ≤ j → t.mem j = s.mem j := by
  have fee := G.buildTime_le C (b := B) (l := Fintype.card J+1) (by omega)
  obtain ⟨d,forest,raw,term,keep,input⟩ := prepareForest dim ready data ne regs
  have loaded := keep.regs.trans regs
  obtain ⟨e,scan,seed,change⟩ := makeSeed_spec dim (keep.ready ready) input
    (by rw [loaded]; rfl) (by rw [loaded]; rfl)
  have fresh := change.ready (keep.ready ready)
  have initial := input.keep change (by decide)
  obtain ⟨z,pairs,pattern,_,left,right⟩ := makeSigned_spec dim fresh initial
    (by rw [change.regs,loaded]; rfl) seed
  have tables := (initial.keep left (by decide)).keep right (by decide)
  have ok := right.ready (left.ready fresh)
  obtain ⟨m,prep,built⟩ := buildTests_spec ok tables pattern
  have region := PageRange.refl (a := stride N) d 0 9 17
  have stable := ((region.write change (by decide)).write left (by decide)).write right (by decide)
  have matrix := seed_page o u (right.packed (left.packed seed (by decide)) (by decide))
  have args := right.regs.trans (left.regs.trans (change.regs.trans loaded))
  obtain ⟨h,factor⟩ := built.from_pages dim ok (keepForest raw stable)
    (stable.vector term (by decide) (by decide)) args tables.edges.graph matrix
  exact ⟨m,(forest.seq (scan.seq (pairs.seq prep))).mono fee,h,factor,
    built.regs.trans (right.regs.trans (left.regs.trans (change.regs.trans keep.regs))),
    built.keep 1 (by decide) tables.labels,
    fun j le => (built.stable.high j le).trans ((stable.high j le).trans (keep.high j le))⟩

/-- Run directly on resident data, with no assumptions on page padding
or the initial contents of the scratch pages. -/
theorem assemble_spec {c : ℝ} (dim : G.Dimensions C N) (depth : Fintype.card J ≤ B+2)
    (ne : u ≠ v) (hd : 0 < δ) (ready : Workspace.Ready w (stride N) s)
    (regs : get s = registers (stride N) (layoutArgs G C o N T L M u δ c))
    (data : Resident G C o u v (stride N) s) :
    ∃ t, Clock.Checked w assemble s t
      (G.buildCost C B + (coreTime G C T L M+outputTime G))
      (G.buildCost C B + (coreSpace G C (stride N)+outputTime G)) ∧
      RAMLib.Algebraic.slice 4 reportEnc w (result G u v c (G.fairSolve C u v T L M δ)) t ∧
      ∀ j, 64+32*stride N ≤ j → t.mem j = s.mem j := by
  obtain ⟨m,prep,h,factor,_,_,keep⟩ := buildSolver_spec dim depth ne ready regs data
  obtain ⟨t,exec,out,high⟩ := fairBody_spec h ne hd factor
  exact ⟨t,exec.prepend prep,out,fun j le => (high j le).trans (keep j le)⟩

theorem layout_program (dim : G.Dimensions C N) (wide : 8 ≤ w) (fit : 16*N < 2^w)
    (size : (ownerCells C u o).length < stride N) (depth : Fintype.card J ≤ B+2)
    (ne : u ≠ v) (hd : 0 < δ) (T L M : ℕ) (c : ℝ) :
    LayoutRun G C o N B w T L M u v δ c := by
  have pc : layoutProgram.size < 2^(w+6) :=
    lt_of_lt_of_le layoutProgram_size (Nat.pow_le_pow_right (by decide) (by omega))
  have pos := dim.pos
  have room : 64+32*stride N < 2^(w+6) := by
    rw [pow_add,stride]; omega
  have len : (layoutInput G C o N T L M u v δ c).length ≤ 100*N := by
    rw [layoutInput,Workspace.length,stride]
    omega
  obtain ⟨⟨j,run,cost⟩,mem⟩ := loaded_program (body := assemble) (h := 3)
    (data := layoutData G C o u v)
    (b := G.buildCost C B + (coreTime G C T L M+outputTime G))
    (B := G.buildCost C B + (coreSpace G C (stride N)+outputTime G))
    (enc := reportEnc) (ret := 4) (result := result G u v c (G.fairSolve C u v T L M δ))
    pc room (layoutArgs_valid dim room size T L M δ c) (by
      intro s ready regs stored
      obtain ⟨t,go,out,_⟩ := assemble_spec dim depth ne hd ready regs (layoutLoaded dim size stored (by decide))
      exact ⟨t,go,out⟩)
  refine ⟨layoutInput_fits dim room size T L M v δ c,len,⟨j,run,by unfold fairCost; omega⟩,?_,?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add (dim.buildCost B) (dim.fairCost T fit L M)
  intro fuel j le t e
  obtain ⟨W,count,fr⟩ := mem fuel j le t e
  refine ⟨W,count.trans ?_,fr⟩
  rw [Nat.add_mul, Nat.add_assoc (G.buildCost C B)]
  exact Nat.add_le_add (dim.buildCost B) (fairSpace_le dim fit)

end GraphAlgorithms.Congestion.Network.Balance
