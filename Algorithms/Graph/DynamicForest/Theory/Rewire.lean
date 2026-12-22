import Algorithms.Foundations.Sequence.Splice
import Algorithms.Graph.DynamicForest.Theory.Records

/-! One preferred-child update. Split the record containing v just before v
and attach a path whose last vertex has parent v. The empty path
clears the old preference. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}
open RAMLib.Sequence
variable {shelf : Shelf V} {r z : Rope V} {f : V → ℝ} {w : ℕ} [Fintype V]

theorem Record.separate (a : Record shelf D f r) (b : Record shelf D f z)
    (d : Preferred p D) (h : Rooted p) (size : Fintype.card V < 2^w) (m : v ∈ r.keys)
    (parent : ∀ ⦃u⦄, z.keys.getLast? = some u → p u v) :
    ∀ x ∈ r.keys, x ∉ z.keys := by
  intro x xr xz
  have eq := a.eq b d h size xr xz
  subst r
  obtain ⟨u,last⟩ : ∃ u, z.keys.getLast? = some u := by
    cases e : z.keys.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp e] at m
    | some u => exact ⟨u,rfl⟩
  exact h.no_return (parent last) (d.lift (b.path.before m last))

theorem Covers.rewire (c : Covers shelf D f) (d : Preferred p D) (h : Rooted p)
    (size : Fintype.card V < 2^w) (b : Record shelf D f z) (v : V)
    (parent : ∀ ⦃u⦄, z.keys.getLast? = some u → p u v) :
    let (s',t) := shelf.splice w v z
    let L := patch D v z.keys
    Covers s' L f ∧ Record s' L f t ∧
    ∃ ys, t.keys = z.keys ++ v::ys := by
  let r := (shelf.fetch w v).1
  obtain ⟨a,xs,ys,eq,_⟩ := c.find v d h size
  change r.items = _ at eq
  have keys : r.keys = xs.map Prod.fst ++ v::ys.map Prod.fst := by simp [Rope.keys,eq]
  have sep := a.separate b d h size (v := v) (by change v ∈ r.keys; simp [keys]) parent
  have nd : (z.keys ++ r.keys).Nodup :=
    List.nodup_append.mpr ⟨b.path.nodup d h,a.path.nodup d h,
      fun x xz y yr he => sep y yr (he ▸ xz)⟩
  have fit : (z.items ++ (v,f v)::ys).length < 2^w := by
    apply fit_of_keys size
    simp only [List.map_append,List.map_cons]
    rw [keys] at nd
    obtain ⟨nz,nr,dis⟩ := List.nodup_append.mp nd
    exact List.nodup_append.mpr
      ⟨nz,(List.nodup_append.mp nr).2.1,fun x m y n => dis x m y (List.mem_append_right _ n)⟩
  obtain ⟨joined,hj,⟨l,left,hl⟩,keep⟩ :=
    Shelf.splice_spec a.holds b.holds eq nd (a.fit d h size) fit
  let t := (shelf.splice w v z).2
  let s' := (shelf.splice w v z).1
  let L := patch D v z.keys
  have kt : t.keys = z.keys ++ v::ys.map Prod.fst := by
    change t.items = _ at joined
    simp [Rope.keys,joined]
  have kl : l.keys = xs.map Prod.fst := by simp [Rope.keys,left]
  have path : Path D (xs.map Prod.fst ++ v::ys.map Prod.fst) := keys ▸ a.path
  change ∀ x ∈ r.keys, x ∉ z.keys at sep
  rw [keys] at sep
  have old : ∀ x ∈ xs ++ (v,f v)::ys, x.2 = f x.1 :=
    fun x m => a.weights x (eq.symm ▸ m)
  have rt : Record s' L f t := by
    refine ⟨hj,?_,?_⟩
    · rw [kt]
      exact path.attach d h b.path fun x m => sep x (List.mem_append_right _ m)
    · intro x m
      change t.items = _ at joined
      rw [joined] at m
      exact (List.mem_append.mp m).elim (b.weights x)
        (fun n => old x (List.mem_append_right _ n))
  have rl : Record s' L f l := by
    refine ⟨hl,?_,?_⟩
    · rw [kl]
      exact path.detach d h fun x m => sep x (List.mem_append_left _ m)
    · intro x m
      rw [left] at m
      exact old x (List.mem_append_left _ m)
  refine ⟨?_,rt,_,kt⟩
  intro x
  by_cases ml : x ∈ l.keys
  · exact ⟨l,ml,rl⟩
  by_cases mt : x ∈ t.keys
  · exact ⟨t,mt,rt⟩
  rw [kt,List.mem_append,not_or] at mt
  rw [kl] at ml
  have mr : x ∉ r.keys := by rw [keys,List.mem_append]; exact not_or.mpr ⟨ml,mt.2⟩
  obtain ⟨o,m,ok⟩ := c x
  have out : ∀ y ∈ o.keys, y ∉ r.keys := fun y n yr =>
    mr ((show o = r from ok.eq a d h size n yr) ▸ m)
  have away : ∀ y ∈ o.keys, y ∉ z.keys := fun y n yz =>
    mt.1 (ok.eq b d h size n yz ▸ m)
  exact ⟨o,m,keep ok.holds (fun y n => fun e =>
    (List.mem_append.mp e).elim (away y n) (out y n)),
    ok.path.unchanged (fun n => out v n (by simp [keys])) away,ok.weights⟩

end GraphAlgorithms.DynamicForest
