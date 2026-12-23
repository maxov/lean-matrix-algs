import Algorithms.Graph.MaxFlow.Fixed.Template
import Computation.Random.Online.Requests
import Computation.Parameters.Cache.CPU
import Mathlib.Tactic.FinCases

/-!
# One maximum-flow program for all graphs

Normalize the raw graph, draw signs into the reserved table, then call
the compiled deterministic continuation with its four measured parameters.
The compiler leaves the sign sampler unchanged.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
open MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat Cslib
open RAMLib.Parameters (Linked Loaded time width CachedCPU)
open GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {w r i : ℕ} {u v : V} {ε : ℝ}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "EdgesN" => Fintype.card E

structure Driver (r : ℕ) where
  room : 92 ≤ r
  tail : CPU r

def clock (i n m k b : ℕ) (ε : ℝ) :=
  collectTime m b + (15*signCount b n+2 + (time (n+m+2^b) i + solveTime n m k b ε+1))

def start (r : ℕ) (xs : Cells) : Data r :=
  (GenericRAM.State.initList (M := real) (.inl 0) xs).data

def execution (code : Flat.Program r) (wide : 2^1 < 2^w) (T : ℕ)
    (G : Network V E) (u v : V) (ε : ℝ) :=
  Online.run (step (signSource w wide) code) T (0,start r (encoded G u v ε))

def CorrectFor (code : Flat.Program r) (w T : ℕ) (G : Network V E) (u v : V) (ε : ℝ)
    (goal : Exit r → Prop) :=
  ∃ wide : 2^1 < 2^w,
    let z := execution code wide T G u v ε
    code.length ≤ 2^w ∧ InputFits w (encoded G u v ε) ∧
    z.IsQueryBounded (signCount G.autoBits N) ∧
    Online.Workspace (signSource w wide) code (0,start r (encoded G u v ε)) T (T+9) ∧
    OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ signCount G.autoBits N ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (goal y))) ≤
      1/2^G.autoBits

def Correct (code : Flat.Program r) (w T : ℕ) (G : Network V E) (u v : V) (ε : ℝ) :=
  CorrectFor code w T G u v ε (Result G u v ε)

namespace Driver
variable (P : Driver r)

include P in
theorem solverRoom : 88 ≤ r := le_trans (by decide) P.room

def vars := Registers.initial P.room
def solver := Registers.initial P.solverRoom
def slots := (signSlots.trans low).trans P.vars
def code := Buffer.pipeline (rename P.vars collect) P.slots P.tail
def out := P.solver 4
def list := P.code.program P.out

def CompiledFor (program : Dimensions → CPU 88) (i : ℕ) :=
  ∀ (d : Dimensions) (s : Source), width d.size i ≤ s.width →
    CachedCPU s (Linked Dimensions.bank d P.solverRoom) (time d.size i) (program d) P.tail

def Compiled := P.CompiledFor Dimensions.program

theorem exists_compiled_for {program : Dimensions → CPU 88}
    (h : Parameters.Template Dimensions.bank program) :
    ∃ r i, ∃ P : Driver r, P.CompiledFor program i := by
  obtain ⟨i,h⟩ := h.costed
  obtain ⟨c,hc⟩ := h (93+i) (by omega)
  exact ⟨_,i,⟨by omega,c⟩,hc⟩

theorem exists_compiled : ∃ r i, ∃ P : Driver r, P.Compiled i :=
  exists_compiled_for Dimensions.template

private theorem preserve {x z : Data r} {s : Source} {p n : ℕ} {t : Fin n → s.Digit}
    (h : Buffer.Prefix s P.slots p x n t z) (j : Fin 92) (hj : 85 ≤ j.val) :
    (view P.vars z).regs j = (view P.vars x).regs j := by
  apply h.reg
  all_goals
    intro e
    have val := congrArg Fin.val e
    simp only [slots,vars,low,signSlots,Registers.initial,Function.Embedding.trans_apply,
      Fin.castLEEmb_apply,Function.Embedding.coeFn_mk,Fin.val_castLE] at val
    omega

omit [DecidableEq V] [DecidableEq E] in
private theorem arguments (pos : 0 < N) {x z : Data r} {s : Source} {p n : ℕ}
    {t : Fin n → s.Digit} (h : Buffer.Prefix s P.slots p x n t z)
    (info : Measured EdgesN N A B (view P.vars x)) (saved : queryRegs u v ε (view P.vars x)) :
    Loaded Dimensions.bank (dimensions G pos) 88 z ∧
      [(view P.solver z).regs 85,(view P.solver z).regs 86,(view P.solver z).regs 87] =
        query u v ε := by
  constructor
  · intro i j eq
    fin_cases i
    · rw [show j = P.vars 88 from Fin.ext eq]
      exact (P.preserve h 88 (by decide)).trans info.edges
    · rw [show j = P.vars 89 from Fin.ext eq]
      exact (P.preserve h 89 (by decide)).trans info.vertices
    · rw [show j = P.vars 90 from Fin.ext eq]
      change z.regs _ = .inl (dimensions G pos).k
      rw [retained]
      exact (P.preserve h 90 (by decide)).trans info.kept
    rw [show j = P.vars 91 from Fin.ext eq]
    exact (P.preserve h 91 (by decide)).trans info.scale
  change queryRegs u v ε (view P.vars z)
  unfold queryRegs
  rw [P.preserve h 85 (by decide),P.preserve h 86 (by decide),P.preserve h 87 (by decide)]
  exact saved

/-- Reuse preprocessing, sampling, compilation and the full failure bound
for any deterministic continuation on the same measured input. -/
theorem correctFor {program : Dimensions → CPU 88} {goal : Exit 88 → Prop} {duration : ℕ}
    (compiled : P.CompiledFor program i) (np : 0 < N)
    (width0 : inputWidth B N EdgesN ≤ w) (large : width (N+EdgesN+2^B) i ≤ w)
    (room : COO.width EdgesN+N+3 < 2^w) (fit : P.code.size < 2^w)
    (solve : ∀ {before : ℕ → ℕ ⊕ ℝ} {y : Exit 24} {s : Data 88},
      G.RawOutput (Fintype.equivFin V) (approximatorRate B) y before →
      view (localReg 64) s = y.2 → [s.regs 85,s.regs 86,s.regs 87] = query u v ε →
      ∃ t, GenericRAM.ExecWithin w (program (dimensions G np)) s t duration ∧
        real.validMove w (t.regs 4) = true ∧ goal (t.regs 4,t)) :
    CorrectFor P.list w
      (collectTime EdgesN B + (15*signCount B N+2 + (time (N+EdgesN+2^B) i + duration+1)))
      G u v ε (fun y => goal (y.1,view P.solver y.2)) := by
  have wide : 2^1 < 2^w := (inputSource B N EdgesN).fits.trans_le
    (Nat.pow_le_pow_right (by decide) width0)
  let x := start r (encoded G u v ε)
  obtain ⟨fits,a,run,ready,data,info,saved⟩ :=
    collect_spec (s := view P.vars x) (wide := wide) (G := G) (u := u) (v := v) (ε := ε)
      (initial_slice _) room width0
  obtain ⟨y,prep,eq,_⟩ := invokeWithin (x := x) P.room run
  change view P.vars y = a at eq
  subst a
  have valid : P.list.length ≤ 2^w := by
    simpa [list,Flat.Block.program] using Nat.succ_le_of_lt fit
  let T := time (N+EdgesN+2^B) i + duration
  have budget := Buffer.pipeline_budget (d := P.tail) prep ready.lift.lift fit P.out
    (collectTime EdgesN B + (15*signCount B N+2 + (T+1)))
  rw [show (signSource w wide).calls = 1 from rfl,one_mul] at budget
  refine ⟨wide,valid,fits,budget,Buffer.pipeline_coins (T := T) (d := P.tail)
    (signLayout B (Fintype.equivFin V)) prep ready.lift.lift fit P.out
    (G.Certificate (approximatorRate B)) (fun y => goal (y.1,view P.solver y.2)) (G.sampled_certificate _) ?_⟩
  intro t z hz ok
  obtain ⟨args,input⟩ := P.arguments np hz info saved
  have raw := data.output (wide := wide) (Fintype.equivFin V) _
    (.inl (signCount B N),view low (view P.vars z)) ⟨rfl,by
      simpa [signSource] using hz.restrict.restrict⟩ ok
  obtain ⟨d,go,ret,ans⟩ := solve (s := view P.solver z) raw rfl input
  have sim := compiled (dimensions G np) (signSource w wide) large
  obtain ⟨e,last,link⟩ := sim.within (y := z) ⟨rfl,args⟩ go
  rw [← link.data] at ret ans
  exact ⟨e,last,ret,ans⟩

theorem correct (compiled : P.Compiled i) (ne : u ≠ v) (pos : 0 < ε) (hi : ε ≤ 1)
    (width0 : inputWidth B N EdgesN ≤ w) (large : width (N+EdgesN+2^B) i ≤ w)
    (room : COO.width EdgesN+N+3 < 2^w) (space : limit G+3 < 2^w) (fit : P.code.size < 2^w) :
    Correct P.list w (clock i N EdgesN A B ε) G u v ε := by
  refine P.correctFor (duration := solveTime N EdgesN A B ε) (goal := Result G u v ε)
    compiled (Fintype.card_pos_iff.mpr ⟨u⟩) width0 large room fit ?_
  intro before y s raw state input
  rw [program_eq]
  exact solve_spec ne pos hi raw state input space

end Driver
end GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
