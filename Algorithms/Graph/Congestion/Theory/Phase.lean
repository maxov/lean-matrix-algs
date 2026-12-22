import Algorithms.Graph.Congestion.Theory.Extend

/-! One indexed phase. Stop when the source list is empty. On valid
input the other stopping branch, an empty bucket when the root cannot
absorb, is unreachable. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {f : E → ℝ} {F : Finset E} {s t : V} {D : V → V → Prop}
  {w : ℕ}
variable {a : Engine V E} {b : Index V} {L : V → V → Prop} {i : ℕ}
  {xs : List V} {e : E} {es : List E}

def phase (G : Network V E) (a : Engine V E) (w n : ℕ) : Option (EngineStep V E) :=
  match a.active with
  | [] => none
  | s::xs =>
    let (b,t,i) := seekRoot a.index w n s
    if 0 < a.sink t then some (sendStep a b w n s t xs i)
    else match a.pool.queues t with
    | [] => none
    | e::_ =>
      let u := G.headAt a.pool.value e
      let (c,v,j) := seekRoot b w n u
      some (extendStep a c w n t u v e (i+j))

/-- Once the search reaches a root with no absorption, its bucket can
be read directly. This also covers the case of a source at the root. -/
theorem Running.nonempty (ok : G.Running a f F D)
    (hs : 0 < a.supply s) (ht : ¬0 < a.sink t) (root : t = (G.query f F s).1) :
    ∃ i es, a.pool.queues t = i::es := by
  obtain ⟨_,rt,⟨_,path⟩,_⟩ := ok.forest.query s
  rw [query] at root
  rw [← root] at rt path
  obtain ⟨i,nz,out⟩ := path.outgoing ok.le ok.hb hs ht
  have m : i ∈ a.pool.queues t :=
    (ok.queues.stored.mem t i).mpr ⟨⟨nz,fun eF => rt i eF out⟩,out⟩
  cases eq : a.pool.queues t with
  | nil => rw [eq] at m; contradiction
  | cons j es => exact ⟨j,es,rfl⟩

theorem Running.phase (ok : G.Running a f F D) (size : Fintype.card V < 2^w) :
    match G.phase a w (Fintype.card V) with
    | none => ∀ v, a.supply v = 0
    | some z => G.Advances a f F D w z := by
  rw [Network.phase]
  cases act : a.active with
  | nil =>
    intro v
    simpa [act] using ok.list.mem v
  | cons s xs =>
    have hs := lt_of_le_of_ne (ok.hb s)
      ((ok.list.mem s).mp (by simp [act])).symm
    have step := ok.index.seekRoot ok.forest size s
    dsimp only
    generalize seekRoot a.index w (Fintype.card V) s = z at step ⊢
    obtain ⟨b,t,i⟩ := z
    obtain ⟨root,L,index,fee⟩ := step
    dsimp only at root fee index ⊢
    split_ifs
    next ht =>
      exact ok.send size act hs index ht root (i := i) (by unfold debt; omega)
    next ht =>
      obtain ⟨e,es,hd⟩ := ok.nonempty hs ht root
      obtain ⟨p,rt,_⟩ := ok.forest.query s
      rw [query] at root
      rw [← root] at p rt
      rw [hd]
      let u := G.headAt a.pool.value e
      have next := index.seekRoot ok.forest size u
      dsimp only
      generalize hy : seekRoot b w (Fintype.card V) (G.headAt a.pool.value e) = y at ⊢
      unfold u at next
      rw [hy] at next

      obtain ⟨c,v,j⟩ := y
      obtain ⟨eq,P,nextIndex,work⟩ := next
      dsimp only at eq nextIndex work ⊢
      rw [eq]
      exact ok.extend size hs p rt ht hd nextIndex (i := i+j) (by unfold debt; omega)

end GraphAlgorithms.Congestion.Network
