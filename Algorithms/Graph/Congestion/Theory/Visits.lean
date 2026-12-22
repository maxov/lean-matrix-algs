import Algorithms.Graph.Congestion.Theory.Calls

/-! Every visit has an earlier hierarchy and a valid boundary
certificate. No appeal to the output of a pending call is needed. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {b k n i : ℕ} {ps : List (V → V)} {xs : List (Finset V)}
  {P Q : V → V} {A C : Finset V}

theorem Cluster.boundary {T : ℝ} (h : G.Cluster P (conductance b) T n A Q xs)
    (hb : 0 < b) (count : i+n = depth b) (reach : G.Reach P A i (conductance b))
    (mem : C ∈ xs) : G.weight P C ≠ 0 ∧ G.BoundaryFlow P C (8*depth b) := by
  obtain ⟨hp,_,room,_⟩ := parameters hb 1
  have r (i : ℕ) (hi : i ≤ depth b) : 96*conductance b*i ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi)
      (show 0 ≤ 192*conductance b by positivity)
    linarith
  induction h generalizing i with
  | zero => simp at mem
  | @both n A R B L Q xs ys nz cm tr _ _ _ _ l right =>
    have le : i ≤ depth b := by omega
    rcases List.mem_cons.mp mem with e|m
    · subst C
      exact ⟨nz,reach.flow (r i le) le⟩
    rcases List.mem_append.mp m with m|m
    · exact l (by omega : i+1+n = depth b)
        (reach.child hp.le (r i le) tr.subset (tr.sends.charge hp.le)) m
    apply right (by omega : i+1+n = depth b) _ m
    apply reach.child hp.le (r i le) sdiff_subset
    rw [incident_sdiff]
    exact tr.sends.charge hp.le
  | @finish n A R B L xs nz cm tr _ _ _ l =>
    have le : i ≤ depth b := by omega
    rcases List.mem_cons.mp mem with e|m
    · subst C
      exact ⟨nz,reach.flow (r i le) le⟩
    exact l (by omega : i+1+n = depth b)
      (reach.child hp.le (r i le) tr.subset (tr.sends.charge hp.le)) m

theorem Build.visit (h : G.Build b k ps xs) (hb : 0 < b) (mem : C ∈ xs) :
    ∃ qs, qs <+: ps ∧ qs.length < ps.length ∧
      (id :: qs).IsChain (G.Step (alpha b k) (beta b)) ∧
      G.weight (last id qs) C ≠ 0 ∧ G.BoundaryFlow (last id qs) C (8*depth b) := by
  induction h with
  | start => simp at mem
  | @extendNamed ps xs Q ys R prev calls _ ih =>
    rcases List.mem_append.mp mem with m|m
    · obtain ⟨qs,hq,len,z⟩ := ih m
      exact ⟨qs,hq.trans (List.prefix_append _ _),by simp; omega,z⟩
    have init : G.Reach (last id ps) univ 0 (conductance b) := by
      intro S
      simp [inside,incident,degree,label_eq]
    exact ⟨ps,List.prefix_append _ _,by simp,prev.chain hb,calls.boundary hb (zero_add _) init m⟩

def Equipped (G : Network V E) (b k : ℕ) (ps : List (V → V)) (C : Finset V) : Prop :=
  let φ := conductance b
  let ε := tolerance (gameRounds b k)
  let K := oracleQuality b k
  let N := (b+4)*G.regionSize C+3
  0 < G.weight (last id ps) C ∧
    (∀ W L, ∃ nn, G.Ready C (G.gameSpokes (last id ps) C W L ε φ) nn ps K N) ∧
    (∀ R, let T := G.pruned ps b C R
          ∃ nn, G.Ready (C \ T) (G.trimSpokes (last id ps) C T (1/(4*2)) φ (φ/16))
            nn ps K N)

theorem Build.equipped (h : G.Build b k ps xs) (g : G.Input b)
    (len : ps.length = b) (mem : C ∈ xs) :
    1 ≤ G.regionSize C ∧ ∃ qs, qs <+: ps ∧ G.Equipped b k qs C := by
  obtain ⟨qs,hq,l,ch,nz,flow⟩ := h.visit g.pos mem
  have ne : C ≠ ∅ := fun z => by simp [z,weight] at nz
  have le : qs.length ≤ b := by omega
  refine ⟨?_,qs,hq,lt_of_le_of_ne (G.weight_nonneg _ _) (Ne.symm nz),
    g.game_ready le ch flow,g.trim_ready le ch flow⟩
  exact (show 1 ≤ C.card from card_pos.mpr (ne_empty_iff_nonempty.mp ne)).trans
    ((Nat.le_add_right _ _).trans (G.induced_size C))

end GraphAlgorithms.Congestion.Network
