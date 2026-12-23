import Applications.Cut.Uniform.Family.Select

/-! A dimension-indexed fair-bit program with the same clock on all
inputs of a given size. The event concerns the returned mask itself. -/
noncomputable section
namespace UniformCut.RAM.Family
open GraphAlgorithms MatrixAlgorithms Work RAMLib RAMLib.Online RAMLib.Online.Flat
open GraphAlgorithms.Congestion.Network
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)
local notation "P" => base n m
local notation "W" => width n m
local notation "src" => source n m
local notation "code" => program n m
local notation "prog" => Flat.Block.program (program n m) 8
local notation "goalScore" => failureScore (Hierarchy.Answer G (width n m))

def clock (n m : ℕ) := (n+m)*bits n^2594

def time (H : Congestion.Network (Fin n) (Fin m)) :=
  1+preprocessTime n m + inputTime H.autoBits N M + selectTime H

set_option exponentiation.threshold 4096 in
theorem time_le {H : Congestion.Network (Fin n) (Fin m)} (hn : 2 ≤ n) (density : m ≤ n^2)
    (input : H.Input (hierarchyDepth n)) : time H ≤ clock n m := by
  have pos := bits_pos n
  have lo := bits_two hn
  let A := (n+m)*bits n^2592
  have first : Hierarchy.deadline H ≤ A := (Hierarchy.deadline_le hn density input).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide)))
  have second : Numerical.Board.playTime (src) N M (H.autoBits+1)+1 ≤ A := by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact Numerical.Board.playTime_le (wide n m) hn density
      (by have := hierarchy_autoBits_le hn input; omega)
  have spare : 2*largest n+2 ≤ A := by
    have growth : bits n*2^5 ≤ A := by
      apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 5)).trans
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right pos (by decide : 6 ≤ 2592)).trans (Nat.le_mul_of_pos_left _ (by omega))
    unfold largest
    omega
  have large : A*2^2 ≤ clock n m := by
    apply (Nat.mul_le_mul_left A (Nat.pow_le_pow_left lo 2)).trans_eq
    unfold A clock
    rw [mul_assoc,← pow_add]
  unfold time selectTime installTime
  unfold Hierarchy.deadline approximatorTime approxTime at first
  omega

def execute := Online.run (step (src) (prog)) (clock n m) (0,start25 G.network.rawCells)

def Correct :=
  Cslib.GenericRAM.Algebraic.InputFits (W) G.network.rawCells ∧
  Workspace (src) (prog) (0,start25 G.network.rawCells) (clock n m) (clock n m+9) ∧
  Cslib.OracleComp.QueriesSatisfy (· = 1) (execute G) ∧
  (execute G).expectReal (fun a => a.result.elim 1 (fun y =>
    Random.miss (Hierarchy.Answer G (W) y))) ≤ ((n:ℝ)^3)⁻¹

theorem correct (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) : Correct G := by
  let conn := (connected_iff G edges pos).mpr connected
  obtain ⟨t,F,cert,call⟩ := preprocessAt_spec G hn edges pos conn density
  let H := roundedNetwork G.src G.dst cert
  have input : H.Input (hierarchyDepth n) := by
    simpa only [List.length_finRange] using rounded_input (graph G edges) (by simpa using hn) cert
  have le : H.autoBits ≤ largest n := hierarchy_autoBits_le hn input
  have room := saved_fit n m
  have init := RAMLib.Algebraic.exec_word (s := initial G.network.rawCells) (dst := 21)
    (by unfold savedEnd at room; omega : (P) < 2^(W))
  obtain ⟨a,prep,data,_⟩ := call (s := (initial G.network.rawCells).set 21 (.inl (P)))
    rfl rfl (initial_slice _) (le_max_left ..) room
  have ready : Cslib.GenericRAM.ExecWithin (W) (Hierarchy.stage (P)) (initial G.network.rawCells) a
      (1+preprocessTime n m) := init.within.seq prep
  have fits := Edges.graph_fits G.network.indexed
    (by rw [Fintype.card_fin]; unfold savedEnd at room; omega : Fintype.card (Fin n) < 2^(W))
    (by rw [Fintype.card_fin]; unfold savedEnd at room; omega)
  refine ⟨fits,workspace ..,allowed (step (src) (prog)) (clock n m) (0,start25 G.network.rawCells),?_⟩
  have place := (Placed.top (s := src) (code) 8 (program_fit n m)).left
  have run := signPhase_spec (G := H) (wide := wide n m) (xs := G.network.rawCells)
    (H := clock n m) (T := selectTime H) (score := goalScore)
    ready data.zero data.rounded (required_fit n m le).1 place rfl
    (by positivity : 0 ≤ 3*((n:ℝ)^5)⁻¹)
    (fun z => select_spec edges hn pos conn data (clock n m) le)
  have bound := run.le (clock n m) le_rfl (fun _ => time_le hn density input)
  rw [failureScore_cost] at bound
  exact bound.trans (setup_risk hn H)

end UniformCut.RAM.Family
