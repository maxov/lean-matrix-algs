import Applications.Cut.Uniform.Reference.ProbeBudget
import Applications.Cut.Uniform.Game.Physical

/-! From an original graph to the cut returned by the numerical game.
The hierarchy runs on the rounded graph. After it halts, its stored rows
fix the pricing layout. Solver tickets use a finite binary grid and
the probe sampler uses scalar searches with arithmetic CDF estimates.
The controller is mathematical, with separate clocked RAM invocations. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms GraphAlgorithms.Elim Work Sides Observed Routing.Partitions SparseTests
open RAMLib.Online.Flat (Exit)
open GraphAlgorithms.Congestion.Network (qualityBound confidence)
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m
local notation "D" => onlineExponent

/-- Reserve the full rate iteration, all power steps and all probes
even on turns that would stop early. This prices the solver invocations
and word generation. The walk supply is shared, but each use gets a full deadline. -/
def solverReservation (n m N : ℕ) :=
  let p := Work.precision n D 5
  N * (RateLoop.rounds n + 6*p + 72*p) * (ticketTime n m + streamDeadline n m)

set_option exponentiation.threshold 1024 in
theorem solverReservation_le {N : ℕ} (hn : 2 ≤ n) (density : m ≤ n^2)
    (cap : N ≤ 5*(bits n^D)^3) :
    solverReservation n m N ≤ Retry.slots n D 5 * ((n+m)*bits n^D) := by
  apply Nat.mul_le_mul _ (ticket_and_solve hn density)
  have h : RateLoop.rounds n ≤ bits n := by simpa using rate_calls vs
  have size := Nat.le_self_pow (show D ≠ 0 by decide) (bits n)
  calc
    _ ≤ 5*(bits n^D)^3 * (80 * (3*D+5+4) * (bits n^D)) := by
      apply Nat.mul_le_mul cap
      unfold Work.precision onlineExponent at *
      omega
    _ = _ := by unfold Retry.slots; ring

def NumericalLayout (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (conn : Network.Connected es G.src G.dst) {t : ℝ} {F : Side ℝ vs}
    (cert : Clipping.Certificate vs es G.src G.dst G.weight t F) (ps : List (Fin n → Fin n)) (loss : ℝ)
    (post : Numerical.Board (Fintype.card (Fin n)) (Fintype.card (Fin m))
      (Fin (countTests ps)) (Fin ps.length) → Prop := fun _ => True) :=
  let H := roundedNetwork G.src G.dst cert
  let K := 2 * qualityBound H.autoBits (confidence H.autoBits H.autoBits)
  let is := List.finRange (countTests ps)
  let ls := List.finRange ps.length
  let test := sideAt ps (show Fintype.card (Fin n) = (vs).length by simp)
  let owner := numbered ps
  let xs := entries es G.src G.dst ls owner
  H.approximatorTime + (Owners.cost m ls.length xs.length + 1) ≤ (n+m)*bits n^D ∧
  limit es is K ≤ 5*(bits n^D)^3 ∧
  solverReservation n m (limit es is K) ≤ Retry.slots n D 5 * ((n+m)*bits n^D) ∧
  probeTime n m ≤ n * bits n^90 ∧
  ∃ (lay : Layout vs is test ls owner) (lower : 1 ≤ K),
    let b : Numerical.Board n m (Fin (countTests ps)) (Fin ps.length) :=
      ⟨G,edges,hn,conn,t,F,cert,is,test,ls,owner,lay,K,lower⟩
    b.PhysicalGuarantee .binary D 5 (ticketWidth n) loss ∧ post b.physical


def NumericalRows (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (conn : Network.Connected es G.src G.dst) {t : ℝ} {F : Side ℝ vs}
    (cert : Clipping.Certificate vs es G.src G.dst G.weight t F) (y : Exit 25) (loss : ℝ) :=
  let H := roundedNetwork G.src G.dst cert
  y.1 = .inl H.hierarchyBase ∧ ∃ ps : List (Fin n → Fin n),
    Cslib.GenericRAM.OutputsSlice y.2.mem H.hierarchyBase
      (ps.flatMap (Congestion.Refinement.row (Fintype.equivFin (Fin n)))) ∧
    ps.length = H.autoBits+1 ∧
    NumericalLayout G edges hn conn cert ps loss

theorem numerical_layout (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (conn : Network.Connected es G.src G.dst) (pos : ∀ e, 0 < G.weight e)
    {t : ℝ} {F : Side ℝ vs} (cert : Clipping.Certificate vs es G.src G.dst G.weight t F)
    (ps : List (Fin n → Fin n)) (len : ps.length = (roundedNetwork G.src G.dst cert).autoBits+1)
    (approx : let H := roundedNetwork G.src G.dst cert
              H.Approximates ps (qualityBound H.autoBits (confidence H.autoBits H.autoBits))) :
    ∃ loss, NumericalLayout G edges hn conn cert ps loss ∧ loss ≤ 3*((n:ℝ)^5)⁻¹ := by
  let H := roundedNetwork G.src G.dst cert
  have input : H.Input (hierarchyDepth n) := by
    simpa only [List.length_finRange] using rounded_input (graph G edges) (by simpa using hn) cert
  let ls := List.finRange ps.length
  let is := List.finRange (countTests ps)
  have size : Fintype.card (Fin n) = (vs).length := by simp
  have ne := numbered_ne ps approx (by simpa using hn)
  have lay := numbered_layout ps size
  have route := numbered_routes ps size (graph G edges) approx
  have length : ls.length = H.autoBits+1 := by rw [List.length_finRange,len]
  obtain ⟨lo,hi,num,_⟩ := online_budget hn input
  have paid := packing_budget hn input ls (numbered ps) length G.src G.dst
  let K := 2 * qualityBound H.autoBits (confidence H.autoBits H.autoBits)
  have low : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by norm_num) lo
  have cap : limit es is K ≤ 5*(bits n^D)^3 := by
    simpa only [List.length_finRange] using layout_limit (graph G edges) lay
      (d := D) (by decide) cert.length_bound ne low (by rw [List.length_finRange]; exact hi)
      (by rw [List.length_finRange,len,List.length_finRange]; exact num)
  have cover := Routing.clipped (graph G edges) conn cert is ne lay.allI (zero_le_one.trans lo) route
  let b : Numerical.Board n m (Fin (countTests ps)) (Fin ps.length) :=
    ⟨G,edges,hn,conn,t,F,cert,is,sideAt ps size,ls,numbered ps,lay,K,low⟩
  have density : m ≤ n^2 := by simpa using cert.length_bound
  obtain ⟨loss,good,bound⟩ := b.physical_controller pos ne cover (by decide) cap .binary
    5 (ticketWidth n) (Incidence.Machine.Stream.width_limits (stream_width hn density)).1
  refine ⟨loss,⟨paid,cap,
    solverReservation_le hn density cap,(probe_budget m hn).2.2,lay,low,good,trivial⟩,?_⟩
  exact bound

theorem numerical_rows (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (conn : Network.Connected es G.src G.dst) (pos : ∀ e, 0 < G.weight e)
    {t : ℝ} {F : Side ℝ vs} (cert : Clipping.Certificate vs es G.src G.dst G.weight t F)
    (y : Exit 25) (ok : (roundedNetwork G.src G.dst cert).ApproxOutput y) :
    ∃ loss, NumericalRows G edges hn conn cert y loss ∧ loss ≤ 3*((n:ℝ)^5)⁻¹ := by
  obtain ⟨base,ps,rows,len,approx⟩ := ok.rows
  obtain ⟨loss,h,bound⟩ := numerical_layout G edges hn conn pos cert ps len approx
  exact ⟨loss,⟨base,ps,rows,len,h⟩,bound⟩

theorem setup_risk (hn : 2 ≤ n) (H : Congestion.Network (Fin n) (Fin m)) :
    1/2^H.autoBits + 3*((n:ℝ)^5)⁻¹ ≤ ((n:ℝ)^3)⁻¹ := by
  have lo : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have size := H.normalized_input.size
  rw [Fintype.card_fin] at size
  calc
    _ ≤ 1/(4*(n:ℝ)^3) + 3*((n:ℝ)^5)⁻¹ := by gcongr
    _ ≤ _ := by field_simp; nlinarith

/-- Transfer the numerical guarantee to any execution producing the
required rows, allowing additional invariants on successful exits. -/
theorem numerical_from (hn : 2 ≤ n)
    (H : Congestion.Network (Fin n) (Fin m))
    {P : Exit 25 → Prop} {z : Cslib.ProbComp (RAMLib.Online.Trace (Exit 25))}
    (risk : z.expectReal (fun a => a.result.elim 1 (fun y => RAMLib.Random.miss (P y))) ≤
      1/2^H.autoBits)
    (Q : Exit 25 → ℝ → Prop) (good : ∀ y, P y → ∃ x, Q y x ∧ x ≤ 3*((n:ℝ)^5)⁻¹) :
    ∃ loss : Exit 25 → ℝ,
      (∀ y, P y → Q y (loss y)) ∧ (∀ y, ¬ P y → loss y = 1) ∧
      z.expectReal (fun a => a.result.elim 1 loss) ≤ ((n:ℝ)^3)⁻¹ := by
  have lo : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have small : 3*((n:ℝ)^5)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact (by norm_num : (3:ℝ) ≤ 2^5).trans (pow_le_pow_left₀ (by norm_num) lo _)
  obtain ⟨loss,ok,bad,avg⟩ := RAMLib.Online.exists_continuation risk (by positivity) small Q good
  exact ⟨loss,ok,bad,avg.trans (setup_risk hn H)⟩

/-- The failure statistic includes bad preparation, solver errors and
timeouts, the sampled walk tests, and the final original-weight comparison. -/
theorem numerical (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) :
    solveDeadline n m ≤ (n+m)*bits n^D ∧
    ∃ (t : ℝ) (F : Side ℝ vs), (t,F.val.toFinset) = thresholdCut G hn ∧
      ∃ cert : Clipping.Certificate vs es G.src G.dst G.weight t F,
      let H := roundedNetwork G.src G.dst cert
      ∃ loss : Exit 25 → ℝ,
        (∀ y, H.ApproxOutput y → NumericalRows G edges hn
          ((connected_iff G edges pos).mpr connected) cert y (loss y)) ∧
        (∀ y, ¬ H.ApproxOutput y → loss y = 1) ∧
        H.approximatorRun.expectReal (fun a => a.result.elim 1 loss) ≤ ((n:ℝ)^3)⁻¹ := by
  have conn := (connected_iff G edges pos).mpr connected
  obtain ⟨valid,cert⟩ := threshold_certificate G hn edges pos conn density
  refine ⟨solveDeadline_le hn density,_,_,by rw [side_toFinset],cert,?_⟩
  intro H
  exact numerical_from hn H H.approximator_risk (NumericalRows G edges hn conn cert)
    (numerical_rows G edges hn conn pos cert)

end UniformCut.RAM
