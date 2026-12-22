import Algorithms.Graph.Congestion.RightWeight

/-! After popping a positive-depth frame two descriptor slots are
free. Save four registers there while measuring the child. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {n w a p r b k d endAt : ℕ} {s : D} {e : V ≃ Fin n}
    {q : Buckets V (E ⊕ E)} {ps : List (V → V)} {l : Layout n} {A : Finset V}
    {xs : List (Region V b k)} {ys : List (V × List V)} {x : Region V b k}

theorem Reached.fits (reach : Reached G ps x xs ys) (le : x.remaining ≤ l.depth) :
    Worklist.Fits Region.remaining l.depth xs := by
  obtain ⟨i,eq⟩ := reach
  have ok : Worklist.Fits Region.remaining l.depth
      (((G.walk ps b k).loop.next^[i] (Worklist.start x)).1) := by
    clear eq
    induction i with
    | zero => exact ⟨le,trivial⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact G.walk_step ps b k ih
  rw [eq] at ok
  exact ok

def rightWeight : Block := Algebraic.Record.withSaved 17 1 [14,2,8,6] readRight

theorem Active.right {tape : Fin (d+1) → Draw V b k}
    (active : Active l e (Region.mk (d+1) A tape) xs ys s)
    (wt : Weighed G ps (Region.mk (d+1) A tape) s) (marked : Marked G ps l e A (tape 0) s)
    (h : WeightInput G e q a p w s) (adj : G.Adjacency q)
    (room : l.Fits w) (addr : l.base = r+n+n) (sep : p+n ≤ r)
    (row : OutputsSlice s.mem r (Refinement.row e (last id ps)))
    (fits : Worklist.Fits Region.remaining l.depth (Region.mk (d+1) A tape::xs)) :
    let z := Region.mk (d+1) A tape
    ∃ t, ExecWithin w rightWeight s t (49*G.regionSize A+49) ∧
      Active l e z xs ys t ∧ Weighed G ps z t ∧ Divided G ps l e A (tape 0) t ∧
      Preserved l l.limit s t := by
  let start := l.base+(Stack.imageOf descriptor xs).length
  have lo : l.base ≤ start := Nat.le_add_right ..
  have gap : start+4 ≤ l.out := by
    have eq : d+1+xs.length ≤ l.depth := fits.1
    unfold start
    rw [extent,Layout.out]
    omega
  have le := room.bounds
  have high : l.tmp+n < 2^w := room
  have size : A.card ≤ n := (card_le_univ _).trans_eq ((Fintype.card_congr e).trans (Fintype.card_fin _))
  have tail : s.regs 17 = .inl start := (Stack.records_iff.mp active.tail).1
  have limit : l.pending+Indexed.GroupStream.size ys+A.card ≤ l.mask := active.data.active
  let B := selected G ps A (tape 0)
  have sub : B ⊆ A := G.trim_subset ps b sdiff_subset
  let Q (u : D) := u.regs 9 = .inr (G.weight (last id ps) (A \ B)) ∧ u.regs 11 = .inr 0 ∧
    ∀ i, (i < start ∨ l.out ≤ i) → (i < l.tmp ∨ l.limit ≤ i) → u.mem i = s.mem i
  obtain ⟨t,go,ptr,regs,u,⟨weight,zero,safe⟩,restore⟩ := Algebraic.Record.withSaved_spec
    (body := readRight) (w := w) (b := 49*G.regionSize A+33) [14,2,8,6] tail active.data.one
    (by decide) (by decide) (by decide) (by decide) (by simp; omega) (by
      simp only [List.map_cons,List.map_nil,active.data.src,active.len,wt.parent,marked.base]
      simp [Algebraic.Record.Valid,admissible]; omega) Q (by
      intro d fr
      have keep (i) (hi : i < start ∨ l.out ≤ i) : d.mem i = s.mem i :=
        fr.mem i (by simp [Set.mem_Ico]; omega)
      have input : WeightInput G e q a p w d := h.keep (fun i hi => keep i (by omega))
      have prev : OutputsSlice d.mem r (Refinement.row e (last id ps)) := by
        apply Algebraic.Record.keepSlice row
        intro i _ hi
        rw [Refinement.row_length] at hi
        exact keep i (by omega)
      have data := active.data.keep (t := d) (by
        intro i hi
        apply fr.reg
        simp at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (fun i low _ => keep i (.inr low))
      obtain ⟨v,run,out,z,rest⟩ := input.readRight adj room addr sep prev sub data.toFixed
        ((fr.reg 6 (by decide)).trans marked.base) ((fr.reg 11 (by decide)).trans wt.zero)
        (fun v hv => (keep _ (by omega)).trans (marked.mask v hv)) data.src
        ((fr.reg 2 (by decide)).trans active.len) limit data.head.1
      have endEq : l.limit = l.tmp+n := rfl
      exact ⟨v,run,Frame.saved run 17 (by decide),Frame.saved run 1 (by decide),
        fun i _ hi => rest i (by simp at hi; omega),out,z,
        fun i g f => (rest i (by omega)).trans (keep i g)⟩)
  have run : ExecWithin w rightWeight s t (49*G.regionSize A+49) := go
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at regs
  have same (i) (g : i < start ∨ l.out ≤ i) (f : i < l.tmp ∨ l.limit ≤ i) :
      t.mem i = s.mem i := (congrFun restore.mem_eq _).trans (safe i g f)
  refine ⟨t,run,⟨active.data.keep ?_ (fun i low hi => same i (.inr low) (.inl (by omega))),
    Stack.Records.keep active.tail ptr (fun i _ hi => same i (.inl hi) (.inl (by change i < start at hi; omega))),
    regs.2.1.trans active.len⟩,⟨(Frame.saved run 15 (by decide)).trans wt.depth,
    (restore.reg 11 (by decide)).trans zero,regs.2.2.1.trans wt.parent⟩,
    ⟨⟨regs.2.2.2.1.trans marked.base,?_⟩,(restore.reg 9 (by decide)).trans weight⟩,?_⟩
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact regs.1 | exact Frame.saved run _ (by decide)
  · intro v hv
    have tmp : l.tmp = l.mask+n := rfl
    exact (same _ (by omega) (by omega)).trans (marked.mask v hv)
  exact fun i hi => same i (by omega) (by omega)

end GraphAlgorithms.Congestion.Network.Traversal
