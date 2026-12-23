import Algorithms.Graph.Congestion.Theory.Hierarchy
import Applications.Cut.Uniform.SparseTests.Theory.Layout

/-! Convert arbitrary lists of vertex partitions to the sparse owner-table
interface. Each occurrence has its own level. Empty and full fibres are
omitted, since neither is a legal cut in the pricing game. -/

noncomputable section
namespace UniformCut.Routing.Partitions
open GraphAlgorithms.Congestion Sides CutCertificate Finset

variable {V E : Type} [Fintype V] [DecidableEq V] (ps : List (V → V))

def valid (i : Fin ps.length × V) : Prop :=
  let S := block (ps.get i.1) i.2
  S.Nonempty ∧ S ≠ univ

instance (i : Fin ps.length × V) : Decidable (valid ps i) := by unfold valid; infer_instance

abbrev Index := {i // valid ps i}

def indices : List (Index ps) := univ.toList

def owner (l : Fin ps.length) (v : V) : Option (Index ps) :=
  if h : valid ps (l,ps.get l v) then some ⟨_,h⟩ else none

variable {vs : List V}

def test (size : Fintype.card V = vs.length) (i : Index ps) : Side ℝ vs := by
  let S := block (ps.get i.val.1) i.val.2
  have lo : 0 < S.card := card_pos.mpr i.property.1
  have hi : S.card < vs.length := by
    rw [← size, ← card_univ]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, i.property.2⟩)
  exact ⟨S.toList,S.nodup_toList,by
    have h : (0:ℝ) < S.card := by exact_mod_cast lo
    have k : (S.card:ℝ) < vs.length := by exact_mod_cast hi
    unfold bal count
    rw [RealCut.count_list,RealCut.count_list,length_toList]
    split <;> linarith⟩

theorem layout (size : Fintype.card V = vs.length) :
    SparseTests.Layout vs (indices ps) (test ps size) (List.finRange ps.length) (owner ps) := by
  refine ⟨nodup_toList _, by simp [indices], List.nodup_finRange _, by simp,
    fun i => i.val.1, ?_⟩
  rintro l v ⟨⟨k,x⟩,hx⟩
  change owner ps l v = _ ↔ k = l ∧ v ∈ (block (ps.get k) x).toList
  simp only [mem_toList,mem_block]
  constructor
  · unfold owner
    split
    · simp [Subtype.ext_iff]
      grind
    simp
  rintro ⟨rfl,rfl⟩
  simp only [owner,dite_eq_left hx]

theorem indices_ne {qs : List (V → V)} (n : 2 ≤ Fintype.card V) :
    indices (levels id qs) ≠ [] := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let l : Fin (levels id qs).length := ⟨0,by simp⟩
  have first : (levels id qs).get l = common id qs := by cases qs <;> rfl
  have eq : block ((levels id qs).get l) ((levels id qs).get l v) = {v} := by
    rw [first]
    ext w
    rw [mem_block,mem_singleton]
    exact ⟨common_finer id qs w v, fun h => by rw [h]⟩
  have h : valid (levels id qs) (l,(levels id qs).get l v) := by
    change (block _ _).Nonempty ∧ block _ _ ≠ univ
    rw [eq]
    refine ⟨singleton_nonempty _,fun bad => ?_⟩
    have := congrArg card bad
    rw [card_singleton,card_univ] at this
    omega
  exact List.ne_nil_of_mem (show (⟨_,h⟩ : Index (levels id qs)) ∈ indices _ by simp [indices])

variable [Fintype E] [DecidableEq E] {es : List E} {G : GraphAlgorithms.Congestion.Network V E}

theorem routes (size : Fintype.card V = vs.length) (g : Graph vs es G.src G.dst) (K : ℝ)
    (h : ∀ d, (∀ P ∈ ps, G.Tests P d) → G.Routes d K) :
    Routing.Routes vs es G.cap G.src G.dst (test ps size) K := by
  have verts : vs.toFinset = univ := by ext; simp [g.allV]
  have edges : es.toFinset = univ := by ext; simp [g.allE]
  intro d zero small
  rw [total_toFinset _ g.ndV,verts] at zero
  have pass : ∀ P ∈ ps, G.Tests P d := by
    intro P hP x
    by_cases ne : (block P x).Nonempty
    · by_cases full : block P x = univ
      · simp [full, zero]
      obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hP
      have b := small ⟨(l,x),ne,full⟩
      change mag (total (block (ps.get l) x).toList d) ≤
        cost es G.cap G.src G.dst (block (ps.get l) x).toList at b
      rw [mag_eq_abs, total_toFinset _ (nodup_toList _), toList_toFinset, cost,
        Current.capacity, total_toFinset _ g.ndE,edges] at b
      simpa only [Current.incidence,Current.indicator,mag_eq_abs,mem_toList,
        GraphAlgorithms.Congestion.Network.cut, GraphAlgorithms.Congestion.Network.cross] using b
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,abs_zero]
    exact G.cut_nonneg _
  obtain ⟨f,eq,hf⟩ := h d pass
  refine ⟨f,?_,fun e => by rw [mag_eq_abs]; exact hf e⟩
  funext v
  rw [Current.divergence,total_toFinset _ g.ndE,edges,← eq]
  rfl

end UniformCut.Routing.Partitions
