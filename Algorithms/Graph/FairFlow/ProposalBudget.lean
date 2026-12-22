import Algorithms.Graph.FairFlow.FromAdjacency

/-! Uniform space and time budgets for a regional proposal.
The workspace is shared across calls. Time is charged only to
the current region and its incident edges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Workspace Finset Traversal SC
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E}
    {b : ℕ} {A U : Finset V} {ps : List (V → V)}
    {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E

def proposalSpace (n m b : ℕ) := 216+64*rowPitch n (3*(n+2*m)) b+n

theorem proposal_space (len : ps.length ≤ b) (nn : ∀ i v, v ∈ U → 0 ≤ c i v) :
    Segment.space (rowPitch U.card (arcCount G U c nn) ps.length)+N ≤ proposalSpace N M b := by
  have count := (G.region_mono (subset_univ U)).trans G.records_total.le
  have size : arcCount G U c nn ≤ 3*(N+2*M) :=
    (G.attach_size U c nn).trans (Nat.mul_le_mul_left _ count)
  refine (Nat.add_le_add_right (Segment.space_le _) _).trans ?_
  unfold proposalSpace rowPitch LevelOrder.pitch Balance.stride LevelOrder.records
  have := card_le_univ U
  gcongr

def setupRate (b : ℕ) := 4096+128*b

theorem proposal_time (len : ps.length ≤ b) (sub : U ⊆ A) (nn : ∀ i v, v ∈ U → 0 ≤ c i v) :
    proposalTime G A U ps.length (arcCount G U c nn) ≤ setupRate b*(G.regionSize A+1) := by
  have u := G.region_mono sub
  have count : A.card ≤ G.regionSize A := by rw [region_size]; omega
  have size := (card_le_card sub).trans count
  have edge : arcCount G U c nn ≤ 3*G.regionSize A :=
    (G.attach_size U c nn).trans (Nat.mul_le_mul_left _ u)
  unfold proposalTime generateTime arcTime setupTime ownerTime Order.orderDepth
  let S := G.regionSize A
  have bound := Nat.log2_le_self ((ps.length+1)*(U.card+3)*2)
  calc
    _ ≤ S*22+S*54+25+S*16+21+21*(3*S)+48+
        (3+((b+1)*(S*20+22)+2+((b+1)*((S+3)*8+12)+(S+3)*6+21)))+
        (4*((b+1)*(S+3)*2+1)+2203) := by
          gcongr
          exact bound.trans (by gcongr)
    _ ≤ _ := by unfold setupRate; dsimp [S]; nlinarith

def proposalRate (b : ℕ) := setupRate b+10*scheduledRate b*(b+4)

variable [DecidableEq E]
local notation "K" => confidence b b

theorem proposal_price (g : G.Input b) (len : ps.length ≤ b) (sub : U ⊆ A)
    (pos : 1 ≤ G.regionSize A)
    (ready : G.Ready U c nn ps (oracleQuality b K) ((b+4)*G.regionSize A+3))
    {δ : ℝ} (lo : tolerance (gameRounds b K) ≤ δ) (hi : δ ≤ 1) :
    proposalTime G A U ps.length (arcCount G U c nn)+10*G.scheduledFee b ps U c (1+δ) ≤
      proposalRate b*(G.regionSize A+1) := by
  have rows := Nat.le_mul_of_pos_right (b+4) pos
  have fee := g.scheduledPrice ps U c nn _ δ ready len (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (G.region_mono (subset_univ A))) _) lo hi
  rw [proposalRate,Nat.add_mul]
  refine Nat.add_le_add (proposal_time len sub nn) ?_
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (fee.trans (Nat.mul_le_mul_left _ (by rw [Nat.mul_add]; omega)))

end GraphAlgorithms.Congestion.Network.Regional
