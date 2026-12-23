import Applications.Cut.Uniform.Solver.Schedule
import Applications.Cut.Uniform.Reference.OnlineBudget
import Applications.Cut.Uniform.Trials.Theory.Finite
import Applications.Cut.Uniform.Rounding.Theory.Bottleneck
import Applications.Cut.Uniform.Reference.Generated
import Applications.Cut.Uniform.Routing.Theory.Numbered
import Applications.Cut.Uniform.Game.MeasuredWork

/-! Continue the verified online approximator with the measured cut game.
The game and packer run on separately initialized inputs. The price of
a shifted solve is still a parameter of the block count. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms Sides Observed MeasureTheory Routing.Partitions SparseTests
open RAMLib.Online.Flat Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open GraphAlgorithms.Congestion.Network (qualityBound confidence)
open Work (bits onlineExponent)

variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m
local notation "P" => bits n ^ onlineExponent

/-- Sample the entire rounded controller input from a fixed number of
fair bits, using exact interval masses. The length depends only on n and c. -/
def finiteRisk (F : Side ℝ vs) (c : ℕ) (out : ControllerOutput n) :=
  let r := Work.precision (vs).length onlineExponent c
  let tape := Grid.sample n m r (5*P^3) (bits n*c)
  RAMLib.Random.mean (fun b => RAMLib.Random.miss
    (∃ S, answer G F (out (tape b)) = some S ∧ Approximation G S))

/-- The stored rows determine both the packing input and every pricing
call. The returned side is from the very engine whose frames are billed. -/
def FromRows (loopfree : ∀ e, G.src e ≠ G.dst e) (t : ℝ) (F : Side ℝ vs)
    (H : Congestion.Network (Fin n) (Fin m)) (y : Exit 25) (c sdd : ℕ)
    (out : ControllerOutput n) : Prop :=
  let b := H.autoBits
  let K := 2 * qualityBound b (confidence b b)
  let d := onlineExponent
  let r := Work.precision (vs).length d c
  y.1 = .inl H.hierarchyBase ∧ ∃ ps : List (Fin n → Fin n),
    Cslib.GenericRAM.OutputsSlice y.2.mem H.hierarchyBase
      (ps.flatMap (Congestion.Refinement.row (Fintype.equivFin (Fin n)))) ∧
    ps.length = b+1 ∧
    let q := countTests ps
    let is := List.finRange q
    let ls := List.finRange ps.length
    let test := sideAt ps (show Fintype.card (Fin n) = (vs).length by simp)
    let owner := numbered ps
    let xs := entries es G.src G.dst ls owner
    let setup := H.approximatorTime + (Owners.cost m ls.length xs.length + 1)
    let N := limit es is K
    setup ≤ (n+m)*P ∧ N ≤ 5*P^3 ∧
    PricedState.Schedule G loopfree is test ls owner t d c N ∧
    (∀ w, Cslib.WordRAM.logWidth 8 (Owners.size (Owners.layout G.src G.dst ls owner)) ≤ w →
      ∃ j, ExecutesSlice (M := real) w (Owners.program.program 18)
        (.initList (.inl 0) (Owners.enc.encode (Owners.layout G.src G.dst ls owner)))
        (Owners.outputEnc.encode (MatrixAlgorithms.indices (SparseTests.RAM.stream xs G.weight).row,
          MatrixAlgorithms.indices (SparseTests.RAM.stream xs G.weight).col)) j ∧
        H.approximatorTime + j ≤ setup) ∧
    ∃ (i : Fin q) (B : Tape.Engine (graph G loopfree) (Fin m ⊕ Fin q) (Tape.Labels es is K)),
      B.u = Clipping.clip vs es t G.weight ∧ B.K = K ∧
      let start := Tape.initial es is test K i
      let tape := Tape.rounded vs (72*r) (Tape.accuracy vs es (Work.tolerance r))
      ∀ z, out z = B.output (MatchTurn.experiment (Fin n) (vs).length d c (Work.tolerance r))
        N start (tape z) ∧ Compared G F (out z) ∧
        let frames := MatchTurn.frames B d c (Work.tolerance r) N start (tape z)
        let bill := Metered.bill vs es G.src G.dst is ls owner B.u K d c setup sdd frames
        bill.1 ≤ 400*(3*d+c+4)*P^4 ∧ bill.2 ≤ 30000*(3*d+c+4)^2*m*P^5 ∧
        ∀ w, Cslib.WordRAM.logWidth 10 (Game.volume n m q xs.length d c) ≤ w →
          Game.Measured B ls owner N d c (Work.tolerance r) start (tape z) w
            (640000*(3*d+c+4)^2*(n+m)*P^5)

variable {t : ℝ} {F : Side ℝ (List.finRange n)}

/-- The rounded capacities fit the hierarchy depth chosen for the original graph. -/
theorem rounded_depth (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (cert : Clipping.Certificate vs es G.src G.dst G.weight t F) :
    (Work.roundedNetwork G.src G.dst cert).Input (Work.hierarchyDepth n) := by
  simpa only [List.length_finRange] using Work.rounded_input (graph G edges) (by simpa using hn) cert

theorem from_rows (hn : 2 ≤ n) (loopfree : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected es G.src G.dst)
    (cert : Clipping.Certificate vs es G.src G.dst G.weight t F)
    (y : Exit 25) (ok : (Work.roundedNetwork G.src G.dst cert).ApproxOutput y)
    (c sdd : ℕ) (price : sdd ≤ (n+m)*P) :
    ∃ out, FromRows G loopfree t F (Work.roundedNetwork G.src G.dst cert) y c sdd out ∧
      controllerRisk G F out ≤ ((n:ℝ)^c)⁻¹ ∧
      finiteRisk G F c out ≤ ((n:ℝ)^c)⁻¹ + 1 / 2^(bits n*c) := by
  let H := Work.roundedNetwork G.src G.dst cert
  have input := rounded_depth G hn loopfree cert
  obtain ⟨base,ps,rows,len,approx⟩ := ok.rows
  let ls := List.finRange ps.length
  let owner := numbered ps
  have size : Fintype.card (Fin n) = (vs).length := by simp
  have ne := numbered_ne ps approx (by simpa using hn)
  have lay := numbered_layout ps size
  have route := numbered_routes ps size (graph G loopfree) approx
  have length : ls.length = H.autoBits+1 := by rw [List.length_finRange,len]
  obtain ⟨lo,hi,num,_⟩ := Work.online_budget hn input
  have paid := Work.packing_budget hn input ls owner length G.src G.dst
  obtain ⟨cap,i,B,bu,bk,calls,risk⟩ :=
    Game.verified (graph G loopfree) hn conn pos cert _ _ ne lo ls owner lay route
      onlineExponent c (by decide) hi (length.le.trans num) _ sdd paid price
  let K := 2 * qualityBound H.autoBits (confidence H.autoBits H.autoBits)
  let r := Work.precision (vs).length onlineExponent c
  let is := List.finRange (countTests ps)
  let start := Tape.initial es is (sideAt ps size) K i
  let out : ControllerOutput n := fun z =>
    B.output (MatchTurn.experiment (Fin n) (vs).length onlineExponent c (Work.tolerance r))
      (limit es is K) start (Tape.rounded vs (72*r) (Tape.accuracy vs es (Work.tolerance r)) z)
  refine ⟨out,⟨base,ps,rows,len,paid,cap,
    PricedState.schedule G loopfree _ _ _ _ t hn conn cert lay (by decide) cap c,?_,i,B,bu,bk,?_⟩,?_⟩
  · intro w wide
    obtain ⟨j,exec,bound⟩ := Owners.build G.src G.dst ls owner G.weight wide
    exact ⟨j,exec,Nat.add_le_add_left bound _⟩
  · dsimp only
    intro z
    exact ⟨rfl,compared G F _,(calls z).1,(calls z).2.1,fun w wide => ((calls z).2.2 w wide).1⟩
  let ok := fun z => ∃ S, answer G F (out z) = some S ∧ Approximation G S
  let N := limit es is K
  have safe : (tapeLaw (drawLaw (Fin n) Cauchy.law)).real
      {z | ¬ (ok z ∧ Work.SmallCodes vs es r N z)} ≤ ((n:ℝ)^c)⁻¹ := by
    apply (measureReal_mono ?_).trans risk
    intro z bad
    rintro ⟨⟨Z,hz,good⟩,small⟩
    change out z = some Z at hz
    exact bad ⟨⟨_,by rw [answer,hz]; rfl,(accurate_iff G _).mp good⟩,small⟩
  refine ⟨(measureReal_mono ?_).trans safe,?_⟩
  · intro z bad good
    exact bad good.1
  apply (Grid.sample_risk n m r (5*P^3) (bits n*c) ok).trans
  apply add_le_add_left
  apply (measureReal_mono ?_).trans safe
  intro z bad
  rintro ⟨success,small⟩
  let z' := Grid.read m (r := r) (L := 5*P^3) (Grid.observe m r (5*P^3) z)
  have same : out z' = out z := by
    apply congrArg Tape.Engine.finish
    apply B.causal
    intro j _ hj
    exact Grid.read_snap small cap hj
  exact bad (show ok z' by unfold ok; rw [same]; exact success)

theorem online_of_certificate (hn : 2 ≤ n) (loopfree : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected es G.src G.dst)
    (cert : Clipping.Certificate vs es G.src G.dst G.weight t F)
    (c sdd : ℕ) (price : sdd ≤ (n+m)*P) :
      let H := Work.roundedNetwork G.src G.dst cert
      H.autoBits ≤ Work.hierarchyDepth n + 2 ∧
      H.approximatorTime ≤ (n+m)*bits n^817 ∧
      ∃ out : Exit 25 → ControllerOutput n,
        (∀ y, H.ApproxOutput y → FromRows G loopfree t F H y c sdd (out y)) ∧
        H.approximatorRun.expectReal (fun a => a.result.elim 1
          (fun y => controllerRisk G F (out y))) ≤ 1/2^H.autoBits + ((n:ℝ)^c)⁻¹ ∧
        H.approximatorRun.expectReal (fun a => a.result.elim 1
          (fun y => finiteRisk G F c (out y))) ≤
            1/2^H.autoBits + (((n:ℝ)^c)⁻¹ + 1 / 2^(bits n*c)) := by
  classical
  let H := Work.roundedNetwork G.src G.dst cert
  have input := rounded_depth G hn loopfree cert
  have pick (y : Exit 25) : ∃ out, H.ApproxOutput y →
      FromRows G loopfree t F H y c sdd out ∧
      controllerRisk G F out ≤ ((n:ℝ)^c)⁻¹ ∧
      finiteRisk G F c out ≤ ((n:ℝ)^c)⁻¹ + 1 / 2^(bits n*c) := by
    by_cases ok : H.ApproxOutput y
    · obtain ⟨out,h⟩ := from_rows G hn loopfree pos conn cert y ok c sdd price
      exact ⟨out,fun _ => h⟩
    exact ⟨fun _ => none,fun h => (ok h).elim⟩
  choose out run using pick
  refine ⟨input.autoBits_le,(Work.online_budget hn input).2.2.2,out,
    fun y h => (run y h).1,?_,?_⟩
  · exact RAMLib.Online.continuation_risk H.approximator_risk _ (by positivity)
      (fun _ => (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      (fun y h => (run y h).2.1)
  apply RAMLib.Online.continuation_risk H.approximator_risk _ (by positivity) _
    (fun y h => (run y h).2.2)
  intro y
  unfold finiteRisk
  dsimp only
  refine (RAMLib.Random.mean_mono (g := fun _ => 1) ?_).trans_eq (RAMLib.Random.mean_const _)
  intro b
  unfold RAMLib.Random.miss
  split <;> simp

/-- No supplied hierarchy, fair-flow routine or local construction price.
A fault or missed deadline in the online run costs one. The second
probability is for the measured controller on its independent draw tape. -/
theorem online (hn : 2 ≤ n) (loopfree : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) (c sdd : ℕ) (price : sdd ≤ (n+m)*P) :
    ∃ (t : ℝ) (F : Side ℝ vs), (t,F.val.toFinset) = thresholdCut G hn ∧
      ∃ cert : Clipping.Certificate vs es G.src G.dst G.weight t F,
      let H := Work.roundedNetwork G.src G.dst cert
      H.autoBits ≤ Work.hierarchyDepth n + 2 ∧
      H.approximatorTime ≤ (n+m)*bits n^817 ∧
      ∃ out : Exit 25 → ControllerOutput n,
        (∀ y, H.ApproxOutput y → FromRows G loopfree t F H y c sdd (out y)) ∧
        H.approximatorRun.expectReal (fun a => a.result.elim 1
          (fun y => controllerRisk G F (out y))) ≤ 1/2^H.autoBits + ((n:ℝ)^c)⁻¹ ∧
        H.approximatorRun.expectReal (fun a => a.result.elim 1
          (fun y => finiteRisk G F c (out y))) ≤
            1/2^H.autoBits + (((n:ℝ)^c)⁻¹ + 1 / 2^(bits n*c)) := by
  have conn := (connected_iff G loopfree pos).mpr connected
  have h := threshold_certificate G hn loopfree pos conn density
  dsimp only at h
  obtain ⟨valid,cert⟩ := h
  refine ⟨_,_,?_,cert,online_of_certificate G hn loopfree pos conn cert c sdd price⟩
  rw [side_toFinset]

end UniformCut.RAM
