import Algorithms.Graph.Queries.Products
import Algorithms.Graph.FairFlow.ApproximatorShape

/-! One online RAM execution from the graph and request vectors. Sampling
and conversion occur once. Only deterministic work depends on the requests. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Queries
open MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Algebraic RAMLib.Online RAMLib.Online.Flat Cslib
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E)
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
variable [DecidableEq E]
local notation "B" => G.autoBits
local notation "K" => G.autoBits+1
local notation "Q" => G.hierarchyBase

def streamBase (ds : List Direction) :=
  max G.reserved (max (Q+(K)*N) (COO.width M + inputSize N (K) ds))

def outputBase (ds : List Direction) := resultBase N M (K) (streamBase G ds) ds

def limit (ds : List Direction) := outputBase G ds + outputSize N (K) ds + N + N

def code (ds : List Direction) :=
  G.throughHierarchy (stage M (streamBase G ds) (inputSize N (K) ds))
    (Registers.rename (localReg 1) (serve N M (K) Q (streamBase G ds) ds))

def clock (ds : List Direction) :=
  stagingTime M (inputSize N (K) ds) + G.approximatorTime + serviceTime N M (K) ds

def wordWidth (ds : List Direction) :=
  max (inputWidth B N M) ((max (limit G ds) (code G ds).size).log2+1)

omit [DecidableEq V] [DecidableEq E] in
theorem width_spec (ds : List Direction) :
    limit G ds < 2^wordWidth G ds ∧ (code G ds).size < 2^wordWidth G ds :=
  max_lt_iff.mp (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
    (le_max_right ..)))

def source (ds : List Direction) : Source :=
  signSource (wordWidth G ds) ((inputSource B N M).fits.trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left ..)))

def encoded (qs : List (Request V)) := G.rawCells ++ inputs (K) qs

def execution (qs : List (Request V)) : ProbComp (Trace (Exit 25)) :=
  let ds := schedule qs
  Online.run (step (source G ds) ((code G ds).program 8)) (clock G ds) (0,start25 (encoded G qs))

def Contract (qs : List (Request V)) :=
  let ds := schedule qs
  let z := execution G qs
  GenericRAM.Algebraic.InputFits (wordWidth G ds) (encoded G qs) ∧
  Online.Workspace (source G ds) ((code G ds).program 8) (0,start25 (encoded G qs))
    (clock G ds) (clock G ds+9) ∧
  OracleComp.QueriesSatisfy (· = 1) z ∧
  (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ signCount B N ∧
  z.expectReal (fun a => a.result.elim 1 (fun y =>
    Random.miss (Result G qs (streamBase G ds) (outputBase G ds) y))) ≤ 1/2^B

/-- One failure bound covers construction, every answer and the retained operator. -/
theorem verified (qs : List (Request V)) : Contract G qs := by
  let ds := schedule qs
  let r := streamBase G ds
  let a := outputBase G ds
  let w := wordWidth G ds
  have input : inputWidth B N M ≤ w := le_max_left ..
  have wide : 2^1 < 2^w := (source G ds).fits
  obtain ⟨room,fit⟩ := width_spec G ds
  change a+outputSize N (K) ds+N+N < 2^w at room
  have keep : G.reserved ≤ r := le_max_left ..
  have rows : Q+(K)*N ≤ r := (le_max_left ..).trans (le_max_right ..)
  have sep : COO.width M + (inputs (K) qs).length ≤ r := by
    rw [inputs_length]
    exact (le_max_right ..).trans (le_max_right ..)
  have base : r+M*3+(inputs (K) qs).length = a := by rw [inputs_length]; rfl
  obtain ⟨d,paid,zero,g,edges,data⟩ := stage_spec (G := G) (xs := inputs (K) qs)
    (r := r) (s := MatrixAlgorithms.initial (encoded G qs)) (initial_slice _)
    (by omega : 1 < 2^w) (by omega) (inputs_valid qs w (K)) sep (by omega)
  rw [inputs_length] at paid
  constructor
  · have raw : GenericRAM.Algebraic.InputFits w G.rawCells := (G.prepare_input (source G ds) input).1
    constructor
    · rw [encoded,List.length_append,rawCells_length]
      exact sep.trans (by omega : r ≤ 2^w)
    intro v hv
    exact (List.mem_append.mp hv).elim (raw.2 v) (inputs_valid qs w (K) v)
  apply G.throughHierarchy_spec (wide := wide) (xs := encoded G qs)
    (T := serviceTime N M (K) ds) paid zero g
    (Registers.rename (localReg 1) (serve N M (K) Q r ds)) 8 (Result G qs r a)
    input (by have := G.limit_le_reserved; omega) fit
  intro z ok same
  exact resume G qs (d := z) (r := r) (by omega) ok
    (Record.keepSlice edges (fun j lo _ => same j (by omega)))
    (Record.keepSlice data (fun j lo _ => same j (by omega))) rows rfl room

/-- A mathematical postcondition on the hierarchy and the actual output
cells, including failure to halt in its error budget. -/
def Meets (qs : List (Request V)) (P : List (V → V) → Cells → Prop) :=
  let ds := schedule qs
  (execution G qs).expectReal (fun a => a.result.elim 1 (fun y =>
    Random.miss (Delivers G qs (streamBase G ds) (outputBase G ds) P y))) ≤ 1/2^B

theorem meets (qs : List (Request V)) (P : List (V → V) → Cells → Prop)
    (prove : ∀ ps, ps.length = K → G.Approximates ps (qualityBound B (confidence B B)) →
      qualityBound B (confidence B B) ≤ 2^56*(B:ℝ)^7 → P ps (answers G ps qs)) :
    Meets G qs P := by
  let ds := schedule qs
  have first := (verified G qs).2.2.2.2
  refine (continuation_risk first (fun y => Random.miss
    (Delivers G qs (streamBase G ds) (outputBase G ds) P y)) (le_refl (0:ℝ)) ?_ ?_).trans_eq
    (add_zero _)
  · intro y
    unfold Random.miss
    split <;> simp
  rintro y ⟨base,ps,len,approx,served,_⟩
  have good : Delivers G qs (streamBase G ds) (outputBase G ds) P y :=
    ⟨base,ps,len,approx,served,prove ps len approx (quality_bound G.solver_input.pos).2⟩
  simp [Random.miss,good]

theorem clock_bound (ds : List Direction) :
    clock G ds ≤ stagingTime M (inputSize N (K) ds) +
      2^560*B^51*(N+2*M+1) + serviceTime N M (K) ds :=
  Nat.add_le_add_right (Nat.add_le_add_left G.approximator_time _) _

variable {V' E' : Type} [Fintype V'] [Fintype E'] {G} {H : Network V' E'}

omit [DecidableEq V] [DecidableEq E] in
/-- Graph and vector entries are runtime data. Same shape and schedule
give the same code, width and instruction budget. -/
theorem same_program (ds : List Direction) (n : N = Fintype.card V')
    (m : M = Fintype.card E')
    (k : Fintype.card ↥(live G.cap) = Fintype.card ↥(live H.cap))
    (b : G.autoBits = H.autoBits) :
    code G ds = code H ds ∧ wordWidth G ds = wordWidth H ds ∧ clock G ds = clock H ds := by
  obtain ⟨body,space⟩ := approximator_shape n m k b
  simp only [wordWidth,limit,clock,code,outputBase,streamBase,throughHierarchy,reserved,
    hierarchyBase,tableStart,approximatorTime,approxTime,n,m,k,b,body,space,and_self]

end GraphAlgorithms.Congestion.Network.Queries
