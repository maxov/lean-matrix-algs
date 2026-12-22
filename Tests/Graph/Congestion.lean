import Algorithms.Graph.Congestion.InstallLevel
import Algorithms.Graph.Congestion.RunHierarchy
import Algorithms.Graph.Congestion.WeightedHierarchy
import Algorithms.Graph.Congestion.Apply
import Algorithms.Graph.Congestion.Construction
import Algorithms.Graph.Congestion.Theory.Reduction

/-! End-to-end clients of the randomized hierarchy on one unit edge. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Client
open Network

private def edge : Network (Fin 2) Unit where
  src _ := 0
  dst _ := 1
  cap _ := 1
  nonneg _ := zero_le_one

example : (RAMLib.Sequence.BlockLabels.leaf ([] : List (Fin 2))).writes = [] := rfl

example : (RAMLib.Sequence.BlockLabels.leaf ([1,0] : List (Fin 2))).writes = [(1,1),(0,1)] := rfl

example [FairRoutine (Fin 2) Unit] (ps : List (Fin 2 → Fin 2))
    (a : Fin (depth 8) → Draw (Fin 2) 8 8) :
    let l := edge.levelLabels 8 8 ps a
    l.writes.length = 2 ∧ SamePartition (edge.trial ps 8 8 (depth 8) Finset.univ a).1 l.name := by
  simpa only [levelLabels,Fintype.card_fin] using
    (edge.leafLabels_root ps 8 8 vertexOrder vertexOrder_perm a).2

example [FairRoutine (Fin 2) Unit] (x : Region (Fin 2) 8 8) (i : ℕ) :
    (((edge.walk [] 8 8).loop.next^[i] (RAMLib.Worklist.start x)).1.length ≤ x.remaining+1) :=
  edge.walk_stack [] 8 8 x i

example : MatrixAlgorithms.Indexed.Stable.side (fun x : Fin 4 => decide (x ≠ 2)) [3,2,0,1] true =
    [3,0,1] := by decide

example : MatrixAlgorithms.Indexed.GroupStream.pack (Equiv.refl (Fin 3)) [] = [] := rfl

example : MatrixAlgorithms.Indexed.GroupStream.pack (Equiv.refl (Fin 3)) [2,0] =
    [.inl 2,.inl 2,.inl 0] := rfl

example (n p d : ℕ) : (Traversal.Layout.limit (n := n) ⟨p,d⟩) = p+(d+1)*2+n*5 :=
  Traversal.Layout.space _

example (b q i n : ℕ) : (Traversal.layout n b q i).next = Traversal.layout n b q (i+1) := by
  simp [Traversal.layout,Traversal.Layout.next,Nat.succ_mul,Nat.add_assoc]

example (n q b : ℕ) (i : Fin b) :
    (Traversal.layout n b q i).limit ≤ Traversal.bound q n b := Traversal.fits_level n i.isLt

example (P : Fin 2 → Fin 2) (A B : Finset (Fin 2))
    (h : edge.weight P B = (71/72)*edge.weight P A) : edge.reduced P A B 2 := by
  unfold reduced
  rw [h]
  norm_num

example (q : RAMLib.Sequence.Buckets (Fin 2) (Unit ⊕ Unit)) (h : edge.Adjacency q)
    (v : Fin 2) : (q v).length = 1 := by
  have len := h.count v
  rw [Nat.add_comm] at len
  fin_cases v <;> simpa [edge,records] using len

example (A : Finset (Fin 2)) (v : Fin 2) (off : v ∉ A) :
    Traversal.restricted (Equiv.refl (Fin 2)) id A v = none := by
  simp [Traversal.restricted,off]

private theorem input : edge.Input 8 := by
  have h := input_bounded (G := edge) (W := 1) (fun _ => le_rfl)
    (by simp [edge]) le_rfl (by simp)
  simpa only [Fintype.card_fin,show sizeBits 2 1 = 8 by decide] using h

private theorem client {b : ℕ} (g : edge.Input b) : ∃ (ps : List (Fin 2 → Fin 2)) (K q : ℝ) (f : Unit → ℝ),
    edge.Approximates ps K ∧ K ≤ 2^56*(b:ℝ)^7 ∧ edge.ApproxMax 0 1 (1/2) q f := by
  have p : (1:ℝ)/2^b < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) g.pos.ne')
  obtain ⟨t,_,_,h,le,_⟩ := SC.risk_exists (lt_of_le_of_lt g.approximator p)
  obtain ⟨q,f,ok⟩ := edge.finish_flow (s := 0) (t := 1) (ε := 1/2)
    (by decide) (by norm_num) (by norm_num) (quality_bound g.pos).1 h
  exact ⟨_,_,q,f,h,le,ok⟩

example : ∃ (ps : List (Fin 2 → Fin 2)) (K q : ℝ) (f : Unit → ℝ),
    edge.Approximates ps K ∧ K ≤ 2^56*8^7 ∧ edge.ApproxMax 0 1 (1/2) q f := by
  simpa only [Nat.cast_ofNat] using client input

example (t : Tape (Fin 2) 8 (confidence 8 8)) (fair localPrice : ℕ) :
    ((edge.generate 8 (confidence 8 8) t).2.map
      (edge.visitBudget 8 (confidence 8 8) fair localPrice)).sum ≤
      constructionBudget 8 (confidence 8 8) fair localPrice 2 1 := by
  simpa only [Fintype.card_fin,Fintype.card_unit] using
    edge.all_tapes_budget 8 _ t fair localPrice

example (fee : FairFee (Fin 2)) (F H : ℕ) (price : edge.Priced 8 (confidence 8 8) fee F) :
    let k := confidence 8 8
    SC.risk (fun t : Tape (Fin 2) 8 k =>
      ∃ cost, edge.ConstructionRun 8 k 8 fee H t cost ∧
        cost ≤ constructionBudget 8 k F H 2 1) ≤ 1/2^8 := by
  have wide : projectionWidth (Fintype.card (Fin 2)) (Fintype.card Unit) ≤ 8 := by
    rw [Fintype.card_fin,Fintype.card_unit]
    decide
  have h := input.metered H price wide
  rw [Fintype.card_fin,Fintype.card_unit] at h
  exact (SC.risk_mono (fun _ ok => ok.2.2)).trans h

-- The reply and the charged tree operations ignore coordinates outside W.
example (φ T : ℝ) (p q : Fin 2 → ℝ) (eq : p 0 = q 0) :
    edge.reply id Finset.univ φ T [] {0} p = edge.reply id Finset.univ φ T [] {0} q :=
  edge.reply_congr _ _ _ _ _ (by simpa using eq)

-- The whole-graph block has zero capacity. Dropping this row would
-- accept the constant positive demand on this edge.
example (r : ℝ) :
    let ps : List (Fin 2 → Fin 2) := [fun _ => 0]
    ¬ edge.Passes ps ((edge.operator ps).matrix.mulVec
      (MatrixAlgorithms.COO.flatten (fun _ => 1))) r := by
  dsimp only
  rw [operator_iff]
  intro h
  have bad := h (fun _ => 0) (by simp) 0
  norm_num [block,cut,cross,Fin.sum_univ_succ] at bad

example : let k := confidence 8 8
    SC.risk (fun t : Tape (Fin 2) 8 k =>
      edge.Evaluates (levels id (edge.generate 8 k t).1) (qualityBound 8 k) 8) ≤ 1/2^8 :=
  input.evaluates le_rfl (by rw [Fintype.card_fin]; decide)

end GraphAlgorithms.Congestion.Client
