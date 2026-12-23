import Algorithms.Graph.MaxFlow.Online
import Algorithms.Graph.MaxFlow.Theory.Schedule

/-! A single online real-RAM run from graph arrays through halt.
The report contains a validation bit, a separating cut and the full
feasible flow in original units. The cut certifies the approximation
against every feasible flow, even when the maximum value is zero. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Online RAMLib.Online.Flat Cslib
open LevelOrder Balance
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E)
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E
local notation "D₀" => LevelOrder.records N A (B+1)
local notation "K" => qualityBound B (confidence B B)

def lengthScale (b Y : ℕ) := iterations b (2^56*b^7) Y

def saveBase := max G.reserved (max (COO.width M+67)
    (max (G.hierarchyBase+(B+1)*N) (MatrixAlgorithms.Workspace.Expanded.limit (stride D₀) A N M)))

def limit := endAt (saveBase G) N A (B+1)

def code := pipeline G (saveBase G) (post N M A B (saveBase G) G.hierarchyBase D₀)

def clock (Y : ℕ) :=
  prefixTime+G.approximatorTime+postTime N M A B D₀ (lengthScale B Y) B (stages B Y)

def wordWidth := max (inputWidth B N M) ((max (limit G) (code G).size).log2+1)

omit [DecidableEq V] [DecidableEq E] in
theorem width_spec : limit G < 2^wordWidth G ∧ (code G).size < 2^wordWidth G :=
  max_lt_iff.mp (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
    (le_max_right ..)))

def source : Source := signSource (wordWidth G) ((inputSource B N M).fits.trans_le
  (Nat.pow_le_pow_right (by decide) (le_max_left ..)))

def encoded (u v : V) (Y : ℕ) (ε : ℝ) :=
  G.rawCells ++ request G u v D₀ (lengthScale B Y) B (stages B Y) (1/(precision B Y:ℝ)) (1+ε)

def execution (u v : V) (Y : ℕ) (ε : ℝ) : ProbComp (Trace (Exit 88)) :=
  Online.run (step (source G) ((code G).program 4)) (clock G Y) (0,start (encoded G u v Y ε))

def report (S : Finset V) (f : E → ℝ) :=
  MatrixAlgorithms.Workspace.reportEnc.encode
    (1,List.ofFn (COO.flatten (indicator S)),List.ofFn (COO.flatten f))

def Result (u v : V) (ε : ℝ) (y : Exit 88) :=
  ∃ (p : ℕ) (S : Finset V) (f : E → ℝ), y.1 = .inl p ∧
    GenericRAM.OutputsSlice y.2.mem p (report S f) ∧
    G.Fair u v (1+ε) S f ∧ G.ApproxMax u v ε (G.sent S f) f ∧ G.cut S ≤ (1+ε)*G.sent S f

def Contract (u v : V) (Y : ℕ) (ε : ℝ) :=
  let z := execution G u v Y ε
  GenericRAM.Algebraic.InputFits (wordWidth G) (encoded G u v Y ε) ∧
  Online.Workspace (source G) ((code G).program 4) (0,start (encoded G u v Y ε))
    (clock G Y) (clock G Y+9) ∧
  OracleComp.QueriesSatisfy (· = 1) z ∧
  (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ signCount B N ∧
  z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (Result G u v ε y))) ≤ 1/2^B

variable {G} {u v : V} {Y : ℕ} {ε : ℝ} {ps : List (V → V)}

omit [DecidableEq E] in
theorem dimension_bound : 16*D₀ < 2^fairWidth B := by
  have h := G.normalized_input.room Finset.univ
  rw [regionSize,records_total] at h
  unfold LevelOrder.records
  simp only [Nat.add_mul,Nat.mul_add] at h ⊢
  omega

theorem result_spec (ne : u ≠ v) (yp : 0 < Y) (pos : 0 < ε) (hi : ε ≤ 1)
    (inv : 1/ε ≤ Y) (ok : G.Approximates ps K)
    {w : ℕ} {s : MatrixAlgorithms.Workspace.Machine}
    (out : slice 4 MatrixAlgorithms.Workspace.reportEnc w
      (restoredResult G u v (1+ε) (G.solverGraph.fairSolve (tests ps) u v
        (lengthScale B Y) B (stages B Y) (1/(precision B Y:ℝ)))) s) :
    GenericRAM.Algebraic.real.validMove w (s.regs 4) = true ∧ Result G u v ε (s.regs 4,s) := by
  have b := G.solver_input.pos
  obtain ⟨bot,top⟩ := quality_bound b
  have compressed := (G.normalized_approximates_iff (zero_le_one.trans bot)).mpr ok
  have ctr := (G.solver_approximates.mpr compressed).controls.reindex (decode V ps.length)
  let z := G.solverGraph.fairSolve (tests ps) u v (lengthScale B Y) B (stages B Y)
    (1/(precision B Y:ℝ))
  have ans : G.solverGraph.Fair u v (1+ε) z.1 z.2 :=
    fair ctr ne G.solver_input.ratio (by positivity : 0 < 2^56*B^7)
      (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using top) yp pos hi inv
  have yes := (G.solverGraph.accepts_iff ..).mpr ans
  have original := ((reindex_fair (orderPerm G.liveOrder)).mp ans).restore
  obtain ⟨p,ptr,fit,_,stored,_⟩ := out
  refine ⟨by rw [ptr]; exact decide_eq_true fit,p,_,_,ptr,?_,original,original.sent pos.le⟩
  change GenericRAM.OutputsSlice s.mem p
    (MatrixAlgorithms.Workspace.reportEnc.encode (restoredResult G u v (1+ε) z)) at stored
  simp only [restoredResult,Balance.result,yes,ite_true] at stored
  exact stored

/-- No fair-flow oracle, input approximator or residual solver is required.
The one error budget covers faults, timeout and every incorrect answer. -/
theorem verified (ne : u ≠ v) (yp : 0 < Y) (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    Contract G u v Y ε := by
  let r := saveBase G
  let w := wordWidth G
  have wide : 2^1 < 2^w := (source G).fits
  obtain ⟨room,fit⟩ := width_spec G
  have keep : G.reserved ≤ r := le_max_left ..
  have sep : COO.width M+67 ≤ r := (le_max_left ..).trans (le_max_right ..)
  have low : G.hierarchyBase+(B+1)*N ≤ r :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have space : MatrixAlgorithms.Workspace.Expanded.limit (stride D₀) A N M ≤ r :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have top : r+67 < 2^w := by
    change endAt r N A (B+1) < 2^w at room
    unfold endAt ownerBase at room
    omega
  have past : G.tableStart ≤ r := by unfold reserved at keep; omega
  have size : 0 < N := Fintype.card_pos_iff.mpr ⟨u⟩
  have dim (ps : List (V → V)) (len : ps.length = B+1) :
      G.solverGraph.Dimensions (tests ps) D₀ := by
    have h := LevelOrder.dimensions G.solverGraph ps size (by omega)
    rw [congrArg (LevelOrder.records N A) len] at h
    exact h
  have small := dimension_bound (G := G)
  apply pipeline_spec (G := G) (wide := wide)
    (post N M A B r G.hierarchyBase D₀) (Result G u v ε)
    (H := postTime N M A B D₀ (lengthScale B Y) B (stages B Y))
    (xs := request G u v D₀ (lengthScale B Y) B (stages B Y) (1/(precision B Y:ℝ)) (1+ε))
    (le_max_left ..) sep top request_length _ keep fit
  · intro s ps len ok input compact rows
    obtain ⟨t,run,out⟩ := post_spec len (dim ps len) small input compact rows ne
      (by unfold precision; positivity) past low space room
    exact ⟨t,run,result_spec ne yp pos hi inv ok out⟩
  · let ps := List.replicate (B+1) (@id V)
    have len : ps.length = B+1 := List.length_replicate
    unfold MatrixAlgorithms.Workspace.Expanded.limit MatrixAlgorithms.Workspace.Expanded.offset
      MatrixAlgorithms.Workspace.Expanded.start at space
    exact request_valid len (dim ps len) (by omega) (by omega)

variable {V' E' : Type} [Fintype V'] [Fintype E'] {H : Network V' E'}

omit [DecidableEq V] [DecidableEq E] in
/-- Neither the terminal pair nor the requested precision changes the
instruction list. Only dimensions and the measured scale specialize it. -/
theorem same_program (Y : ℕ) (n : N = Fintype.card V') (m : M = Fintype.card E')
    (k : A = Fintype.card ↥(live H.cap)) (b : B = H.autoBits) :
    code G = code H ∧ wordWidth G = wordWidth H ∧ clock G Y = clock H Y := by
  obtain ⟨body,space⟩ := approximator_shape n m k b
  simp only [wordWidth,limit,clock,code,pipeline,saveBase,reserved,hierarchyBase,tableStart,
    approximatorTime,approxTime,n,m,k,b,body,space,and_self]

end GraphAlgorithms.Congestion.Network.MaxFlow
