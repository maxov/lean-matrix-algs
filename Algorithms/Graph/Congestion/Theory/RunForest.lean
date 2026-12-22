import Algorithms.Graph.Congestion.Theory.ForestEvents
import Algorithms.Graph.Congestion.Theory.WalkForest

/-! Deterministic extraction from finite ordered streams. On a valid
instance the outgoing edge lookup succeeds whenever the root cannot
absorb flow. Each send and cancellation uses the actual bottleneck. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E)

def runForest : ℕ → (V → ℝ) → (V → ℝ) → (E → ℝ) → Finset E → (V → V → ℝ) × ℕ × List (Event V)
  | 0,_,_,_,_ => (0,0,[])
  | k+1,b,r,f,F =>
    match first? (live b) with
    | none => (0,0,[])
    | some s =>
      let (t,g) := G.query f F s
      if 0 < r t then
        let q := pathAmount f g (min (b s) (r t))
        let f' := f - fun i => q*g i
        let (M,a,ops) := runForest k (debit b s q) (debit r t q) f' (F ∩ live f')
        (augment M s t q,a+1+cuts F f',.expose s :: (G.dropEvents f F f' ++ ops))
      else
        match first? (G.leaving f (live f) t) with
        | none => (0,0,[])
        | some e =>
          let (u,z) := G.query f F (G.headAt f e)
          if u = t then
            let q := pathAmount f z (min |f e| |f e|)
            let f' := f - loopFlow f z e q
            let (M,a,ops) := runForest k b r f' (F ∩ live f')
            (M,a+1+cuts F f',.expose s :: .expose (G.headAt f e) ::
              (G.dropEvents f F f' ++ ops))
          else
            let (M,a,ops) := runForest k b r f (insert e F)
            (M,a+1,.expose s :: .expose (G.headAt f e) ::
              .link (G.tailAt f e) (G.headAt f e) :: ops)

variable {G} {b r : V → ℝ} {f : E → ℝ} {F : Finset E} {k : ℕ}

omit [DecidableEq V] in
theorem no_supply (h : live b = ∅) (s : V) : b s = 0 := by
  by_contra nz
  have m := (mem_live b s).mpr nz
  rw [h] at m
  exact notMem_empty _ m

omit [DecidableEq V] [Fintype V] in
theorem Forest.same_root (h : G.Forest f F) {s t u : V} (a : G.follows f F s t)
    (b : G.follows f F s u) (rt : G.root f F t) (ru : G.root f F u) : t = u := by
  have uniq : Relator.RightUnique (G.successor f F) := by
    rintro _ _ _ ⟨e,he,rfl,rfl⟩ ⟨i,hi,eq,rfl⟩
    rw [h.unique i hi e he eq]
  rcases Relation.ReflTransGen.total_of_right_unique uniq a b with c|c
  · rcases c.cases_head with eq|⟨_,⟨i,hi,eq,_⟩,_⟩
    · exact eq
    exact (rt i hi eq).elim
  rcases c.cases_head with eq|⟨_,⟨i,hi,eq,_⟩,_⟩
  · exact eq.symm
  exact (ru i hi eq).elim

theorem runForest_spec (h : G.Forest f F)
    (le : ∀ v, b v - r v ≤ G.net f v) (hb : ∀ u, 0 ≤ b u) (hr : ∀ v, 0 ≤ r v)
    (fuel : credit b r f F ≤ k) :
    let z := G.runForest k b r f F
    G.Extraction b r f F z.1 z.2.1 ∧ Legal (G.successor f F) z.2.2 ∧ z.2.2.length ≤ 3*z.2.1 := by
  induction k generalizing b r f F with
  | zero =>
    have z : (live b).card = 0 := by unfold credit pending at fuel; omega
    exact ⟨.done (no_supply (card_eq_zero.mp z)),.done h.rooted,le_rfl⟩
  | succ k ih =>
    rw [runForest]
    cases hs : first? (live b) with
    | none => exact ⟨.done (no_supply (first_none hs)),.done h.rooted,le_rfl⟩
    | some s =>
      have pos := lt_of_le_of_ne (hb s) ((mem_live _ _).mp (first_mem hs)).symm
      have spec := h.query s
      dsimp only
      generalize G.query f F s = z at spec ⊢
      obtain ⟨t,g⟩ := z
      obtain ⟨reach,rt,⟨A,path⟩,sub⟩ := spec
      dsimp only
      split
      next ht =>
        let q := pathAmount f g (min (b s) (r t))
        let j := fun i => q*g i
        obtain ⟨qp,bl,rl,hj,pay,lt⟩ := path.peel pos ht
        have rest (v) : debit b s q v - debit r t q v ≤ G.net (f-j) v := by
          have eq : G.net (f-j) + G.net j = G.net f := by rw [← net_add,sub_add_cancel]
          rw [← sub_eq_of_eq_add eq.symm,show G.net j = pair s t q from hj]
          simp only [debit,Pi.sub_apply,pair]
          linarith [le v]
        have drop := credit_drop (j := j) (b := b) (r := r)
          (b' := debit b s q) (r' := debit r t q) h.sub pay lt
        have run := ih (h.retain (j := j) pay) rest (debit_nn hb bl) (debit_nn hr rl)
          (by omega)
        refine ⟨.send pos ht rt path sub qp bl rl pay lt run.1,
          .expose s (h.drop_events (j := j) pay run.2.1),?_⟩
        have count := run.2.2
        simp only [List.length_cons,List.length_append,dropEvents,List.length_map,length_toList,cuts]
        exact (show ∀ x a y : ℕ, x ≤ 3*a → y+x+1 ≤ 3*(a+1+y) by intros; omega) _ _ _ count
      next ht =>
        cases pick : first? (G.leaving f (live f) t) with
        | none =>
          obtain ⟨e,nz,out⟩ := path.outgoing le hb pos ht
          have m : e ∈ G.leaving f (live f) t := mem_filter.mpr ⟨(mem_live _ _).mpr nz,out⟩
          rw [first_none pick] at m
          exact (notMem_empty _ m).elim
        | some e =>
          obtain ⟨m,out⟩ := mem_filter.mp (first_mem pick)
          have ne := (mem_live _ _).mp m
          have off : e ∉ F := fun m => rt _ m out
          have spec := h.query (G.headAt f e)
          generalize queried : G.query f F (G.headAt f e) = x at spec ⊢
          obtain ⟨u,z⟩ := x
          obtain ⟨p,ru,⟨B,loop⟩,tree⟩ := spec
          dsimp only
          rw [queried]
          dsimp only
          split
          next eq =>
            subst u t
            have zero : z e = 0 := by_contra fun nz => off (tree ((mem_live _ _).mpr nz))
            let q := pathAmount f z (min |f e| |f e|)
            obtain ⟨qp,pay,lt⟩ := loop.cancel ne zero
            let j := loopFlow f z e q
            have rest (v) : b v - r v ≤ G.net (f-j) v := by
              have eq : G.net (f-j) + G.net j = G.net f := by rw [← net_add,sub_add_cancel]
              rw [show G.net j = 0 from loop.loop_net _,add_zero] at eq
              rw [eq]
              exact le v
            have sat : pending b r (f-j) < pending b r f := Nat.add_lt_add_left lt _
            have drop := credit_drop (j := j) h.sub pay sat
            have run := ih (h.retain (j := j) pay) rest hb hr (by omega)
            refine ⟨.cancel pos reach rt ht ne rfl loop tree qp pay lt run.1,
              .expose s (.expose _ (h.drop_events (j := j) pay run.2.1)),?_⟩
            have count := run.2.2
            simp only [List.length_cons,List.length_append,dropEvents,List.length_map,
              length_toList,cuts]
            exact (show ∀ x a y : ℕ, x ≤ 3*a → y+x+1+1 ≤ 3*(a+1+y) by intros; omega) _ _ _ count
          next distinct =>
            have dis : ¬G.follows f F (G.headAt f e) t :=
              fun r => distinct (h.same_root p r ru rt)
            have step := h.link ne (by rwa [out]) (by rwa [out])
            have drop := credit_link (b := b) (r := r) h.sub ne off
            have run := ih step le hb hr (by omega)
            refine ⟨.link pos reach rt ht ne out dis run.1,
              .expose s (.expose _ (.link (step.splice off) run.2.1)),?_⟩
            have count := run.2.2
            simp only [List.length_cons]
            exact (show ∀ x a : ℕ, x ≤ 3*a → x+1+1+1 ≤ 3*(a+1) by intros; omega) _ _ count

theorem extract_forest (h : G.Forest f F)
    (le : ∀ v, b v - r v ≤ G.net f v) (hb : ∀ u, 0 ≤ b u) (hr : ∀ v, 0 ≤ r v) :
    ∃ M a, G.Extraction b r f F M a :=
  ⟨_,_,(runForest_spec h le hb hr (le_refl _)).1⟩

end GraphAlgorithms.Congestion.Network
