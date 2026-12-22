import Algorithms.Matrix.Sparse.Theory.Layered
import Algorithms.Graph.FairFlow.Theory.Generate
import Algorithms.Graph.FairFlow.Theory.SeedTable

/-! Row owners for compact fair instances and the final hierarchy.
Assign a repeated part to one of its levels. Hub singletons share a
level, and the extra singleton for the seed gets its own level. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms MatrixAlgorithms.COO
variable {V E I L : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (C : I → Finset V) (u : V)

omit [Fintype V] in
theorem cut_layers [Fintype L] [DecidableEq I] (a : Layered C L) (i : I) :
    (∑ l, ∑ e, Layered.charge (a.owner l (G.src e)) (a.owner l (G.dst e)) (G.cap e) i) =
      G.cut (C i) := by
  rw [sum_comm,cut]
  apply sum_congr rfl
  intro e _
  rw [a.charge_sum]
  by_cases x : G.src e ∈ C i <;> by_cases y : G.dst e ∈ C i <;> simp [cross,x,y]

def seedLayers (a : Layered C L) : Layered (seedCandidate C u) (Option L) :=
  Layered.ofDisjoint (Option.map a.level) (by
    rintro (_|i) (_|j) h v x y
    · rfl
    · contradiction
    · contradiction
    exact congrArg some (a.unique (Option.some.inj h) x y))

variable [Fintype I]

theorem rowAt_inj : Function.Injective (rowAt (I := I)) := by
  have nd : (options I).Nodup := by
    rw [options,List.nodup_cons]
    exact ⟨by simp,List.Nodup.map (Option.some_injective _) (by simp [nodup_toList])⟩
  intro i j eq
  exact Fin.ext (congrArg (@Fin.val (options I).length) (nd.get_inj_iff.mp eq))

def costLayers (a : Layered C L) : Layered (seedPart C u) (Option L) :=
  (seedLayers C u a).reindex rowAt rowAt_inj

variable (U : Finset V) (ps : List (V → V))

def finalLayers : Layered (testsAt ps) (Fin ps.length) :=
  ⟨Prod.fst,fun l v => some (l,ps.get l v),by
    rintro l v ⟨k,x⟩
    simp only [Option.some.injEq,Prod.mk.injEq,testsAt,mem_block]
    grind⟩

private def nameAt (l : Option (Fin ps.length)) (v : ↥(retained U)) : V ⊕ Option Bool :=
  match l,v.val with
  | some k,.inl x => .inl (ps.get k x)
  | _,z => z

private theorem represented (S : ↥(family U ps)) :
    ∃ l : Option (Fin ps.length), ∃ x, ∀ v, v ∈ S.val ↔ nameAt U ps l v = x := by
  obtain ⟨S,h⟩ := S
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_erase.mp h).2
  rcases i with i|⟨k,x⟩
  · refine ⟨none,.inr i,?_⟩
    intro v
    change v ∈ ({Sum.inr i} : Finset (V ⊕ Option Bool)).subtype (· ∈ retained U) ↔ _
    simp [nameAt]
  refine ⟨some k,.inl x,?_⟩
  rintro ⟨v|j,hv⟩
  all_goals
    simp only [mem_subtype]
    first
    | change Sum.inl v ∈ (block (ps.get k) x ∩ U).disjSum (∅ : Finset (Option Bool)) ↔ _
    | change Sum.inr j ∈ (block (ps.get k) x ∩ U).disjSum (∅ : Finset (Option Bool)) ↔ _
    simp [retained] at hv
    simp [nameAt,hv]

def compactLayers :
    Layered (fun i : ↥(family U ps) => i.val) (Option (Fin ps.length)) :=
  Layered.ofDisjoint (fun i => (represented U ps i).choose) (by
    intro i j same v m n
    obtain ⟨x,hx⟩ := (represented U ps i).choose_spec
    obtain ⟨y,hy⟩ := (represented U ps j).choose_spec
    rw [same] at hx
    have eq := ((hx v).mp m).symm.trans ((hy v).mp n)
    apply Subtype.ext
    ext w
    rw [hx,hy,eq])

end GraphAlgorithms.Congestion.Network
