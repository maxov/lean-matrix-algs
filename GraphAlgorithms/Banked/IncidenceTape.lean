import GraphAlgorithms.Banked.IncidenceInit

/-! Finite input tapes. Ticket q selects from a pool of q+1 vertices.
Each pivot has a disjoint row of pair tickets. The program copies only
the live prefix of that row, even if the incidence list has stale cells. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset
variable {n M : ℕ} {s : Memory} {D : Finset (Fin n)} {H L : Bag n} {k : Fin n}

abbrev Ticket := Set.Ico (0:ℝ) 1

structure Supply (n M : ℕ) where
  pick : Fin n → Ticket
  u : Fin n → Fin M → Ticket
  v : Fin n → Fin M → Ticket

variable (w : Supply n M)

structure Loaded (s : Memory) : Prop where
  pick : ∀ i : Fin n, s.scalar 24 i = (w.pick i).val
  u : ∀ x (i : Fin M), s.scalar 25 (addr x i) = (w.u x i).val
  v : ∀ x (i : Fin M), s.scalar 26 (addr x i) = (w.v x i).val

theorem Loaded.frame {w : Supply n M} {W : Region} {t : Memory}
    (h : Loaded w s) (f : Frame W s t) (a : ¬W (.scalar 24)) (b : ¬W (.scalar 25))
    (c : ¬W (.scalar 26)) : Loaded w t := by
  constructor
  · intro i; rw [f.scalar _ a,h.pick i]
  · intro x i; rw [f.scalar _ b,h.u x i]
  intro x i; rw [f.scalar _ c,h.v x i]

theorem fits (k : Fin n) (le : L.length ≤ M) : degree L k ≤ M :=
  (List.length_filter_le _ _).trans le

def input (k : Fin n) (le : L.length ≤ M) :=
  request L k (fun i => (w.u k (i.castLE (fits k le))).val)
    (fun i => (w.v k (i.castLE (fits k le))).val)
    (fun _ => (w.u _ _).property) (fun _ => (w.v _ _).property)

def pairs (k : Fin n) (le : L.length ≤ M) : Tape (degree L k) :=
  (input w k le).input.pairs

def feed : Extended 0 := .forRange Quantile.count
  (.store 10 idx (.load 25 position) ;; .store 11 idx (.load 26 position))

theorem feed_spec (le : L.length ≤ M) (h : Ready D H k s)
    (buf : Buffer k (star L k) s) (bits : s.nat 8 1 = Nat.clog 2 (degree L k))
    (supply : Loaded w s) :
    let r := RealRAM.run feed emptyEnv s
    Ready D H k r.value ∧ (RAM.Source n).holds (input w k le) r.value ∧
      r.usage.steps ≤ 3 + degree L k * 22 := by
  let I (j : ℕ) (t : Memory) := t.nat = s.nat ∧ t.scalar 25 = s.scalar 25 ∧
    t.scalar 26 = s.scalar 26 ∧ ∀ i < j, t.scalar 10 i = s.scalar 25 (addr k i) ∧
      t.scalar 11 i = s.scalar 26 (addr k i)
  have loop : Hoare feed (· = s) (I (degree L k)) (3 + degree L k * 22) := by
    apply Hoare.loop_const _ _ I 20
    · rintro _ rfl; exact ⟨buf.len,rfl,rfl,rfl,by simp⟩
    intro i _ t ht
    refine ⟨?_,le_rfl⟩
    have a : position.read (push i emptyEnv) t = addr k i := by
      change t.nat 18 0 + t.nat 0 0 * i = _
      rw [ht.1,h.chosen,h.rows.dim]; rfl
    change I (i+1) ((t.write 10 i (t.scalar 25 (position.read (push i emptyEnv) t))).write 11 i
      (t.scalar 26 (position.read (push i emptyEnv) t)))
    rw [a]
    refine ⟨ht.1,ht.2.1,ht.2.2.1,fun j hj => ?_⟩
    by_cases eq : j = i
    · simp [Memory.write,eq,ht.2.1,ht.2.2.1]
    simpa [Memory.write,eq] using ht.2.2.2 j (by omega)
  obtain ⟨⟨eq,_,_,cells⟩,tm⟩ := loop s rfl
  have f := feed.frame emptyEnv s
  have keep : Ready D H k (RealRAM.run feed emptyEnv s).value := by
    refine ⟨h.rows.frame f ?_ ?_ ?_ ?_,h.flags.frame f ?_,(congrFun (f.nat 18 ?_) 0).trans h.chosen⟩
    all_goals simp [feed,Code.writes,Region.union,scalarBank]
  refine ⟨keep,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,tm⟩
  · rw [eq]; exact buf.len
  · rw [eq]; exact bits
  · intro i
    rw [f.scalar 9 (by simp [feed,Code.writes,Region.union,scalarBank])]
    exact (buf.cells i i.isLt).2
  · exact fun i => (cells i i.isLt).1.trans (supply.u k (i.castLE (fits k le)))
  · exact fun i => (cells i i.isLt).2.trans (supply.v k (i.castLE (fits k le)))
  intro i
  rw [eq]; exact (buf.cells i i.isLt).1

def updateRow := collect ;; feed ;; RAM.program ;; commit

theorem updateRow_spec (fresh : k ∉ D) (e : live D H = L) (le : L.length ≤ M)
    (h : Ready D H k s) (sup : Loaded w s) :
    let t := pairs w k le
    let r := RealRAM.run updateRow emptyEnv s
    Rows (H ++ batch L k t) r.value ∧ Marked (insert k D) r.value ∧
    live (insert k D) (H ++ batch L k t) = update L k t ∧
    r.value.nat 18 0 = k.val ∧ (RAM.Source n).holds (input w k le) r.value ∧
    r.usage.steps ≤ work (degree H k) (degree L k) + (3 + degree L k * 22) := by
  subst L
  obtain ⟨ready,buf,bits,c⟩ := collected fresh h
  have saved := sup.frame (collect.frame emptyEnv s)
    (by simp [collect,readRow,visit,accept,depth,tick,double,Code.writes,Region.union,scalarBank])
    (by simp [collect,readRow,visit,accept,depth,tick,double,Code.writes,Region.union,scalarBank])
    (by simp [collect,readRow,visit,accept,depth,tick,double,Code.writes,Region.union,scalarBank])
  obtain ⟨next,src,f⟩ := feed_spec w le ready buf bits saved
  obtain ⟨rows,marked,p⟩ := finish_batch _ next src
  have savedInputs {s : Memory} (a : RAM.Star n) (src : (RAM.Source n).holds a s)
      (chosen : s.nat 18 0 = k.val) :
      let z := (RealRAM.run (RAM.program ;; commit) emptyEnv s).value
      z.nat 18 0 = k.val ∧ (RAM.Source n).holds a z := by
    have fr := (RAM.program ;; commit).frame emptyEnv s
    refine ⟨(congrFun (fr.nat _ ?_) _).trans chosen,
      ⟨(congrFun (fr.nat _ ?_) _).trans src.1.1,(congrFun (fr.nat _ ?_) _).trans src.1.2.1,
      fun i => (congrFun (fr.scalar _ ?_) _).trans (src.1.2.2.1 i),
      fun i => (congrFun (fr.scalar _ ?_) _).trans (src.1.2.2.2.1 i),
      fun i => (congrFun (fr.scalar _ ?_) _).trans (src.1.2.2.2.2 i)⟩,
      fun i => (congrFun (fr.nat _ ?_) _).trans (src.2 i)⟩
    all_goals simp [RAM.program,Quantile.program,Quantile.phase,Quantile.scan,Quantile.scanBody,
      Quantile.body,Quantile.search,Quantile.bisect,Quantile.bank,RAM.emit,RAM.writeEdge,
      commit,scatter,addEdge,appendOne,mark,Code.writes,Region.union,scalarBank]
  have facts := savedInputs _ src next.chosen
  refine ⟨rows,marked,insert_batch _ _ _ _,facts.1,facts.2,(Nat.add_le_add c (Nat.add_le_add f p)).trans ?_⟩
  change _ + (_ + (batchCost (degree (live D H) k) + (7 + degree (live D H) k * 72))) ≤ _
  unfold work
  omega

end
end GraphAlgorithms.Elim.Incidence
