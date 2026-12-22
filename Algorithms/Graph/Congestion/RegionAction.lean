import Algorithms.Graph.Congestion.RegionBuffers

/-! Dispatch a prepared region. A leaf contributes a group, while
a split pushes the right child first so the left child is visited first. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [DecidableEq V] [Fintype V] {b k n w : ℕ} {s t : D}
  {l : Layout n} {a : Region V b k} {xs cs : List (Region V b k)}
  {ys gs : List (V × List V)} {e : V ≃ Fin n}

structure Live (l : Layout n) (e : V ≃ Fin n) (xs : List (Region V b k))
    (ys : List (V × List V)) (s : D) : Prop where
  fits : Worklist.Fits Region.remaining l.depth xs
  stack : Pending l xs s
  data : Buffers l e xs ys s

inductive Decision (l : Layout n) (e : V ≃ Fin n) (a : Region V b k) (s : D) :
    List (Region V b k) → List (V × List V) → Prop
  | leaf (flag : s.regs 23 = .inl 0) : Decision l e a s [] (leafGroups a.vertices)
  | split (x y : Region V b k) (flag : s.regs 23 = .inl 1)
      (sub : x.vertices ⊆ a.vertices) (right : y.vertices = a.vertices \ x.vertices)
      (dl : s.regs 15 = .inl x.remaining) (dr : s.regs 20 = .inl y.remaining)
      (base : s.regs 6 = .inl l.mask) (zero : s.regs 11 = .inr 0)
      (mask : ∀ v ∈ a.vertices, s.mem (l.mask+(e v).val) = .inr (if v ∈ x.vertices then 1 else 0)) :
      Decision l e a s [x,y] []

def dispatch : Block :=
  .branch (belowLength 0 23) (.seq repack pushBoth) GroupStream.appendGroup

theorem dispatch_spec (room : l.Fits w)
    (h : Buffers l e (a::xs) ys s) (st : Pending l xs s)
    (len : s.regs 2 = .inl a.vertices.card) (answer : Decision l e a s cs gs)
    (next : Worklist.Fits Region.remaining l.depth (cs ++ xs)) :
    ∃ t, ExecWithin w dispatch s t (a.vertices.card*27+25) ∧
      Live l e (cs ++ xs) (ys ++ gs) t ∧
      ∀ j, j < l.base ∨ l.limit ≤ j → t.mem j = s.mem j := by
  have le := room.bounds
  cases answer with
  | leaf flag =>
    have test := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w) h.zero flag
    obtain ⟨t,⟨cost,bound,run⟩,data,rest⟩ := h.finish room len
    have go : ExecWithin w GroupStream.appendGroup s t cost := ⟨cost,le_rfl,run⟩
    have keep (j) (hj : j < l.out ∨ l.limit ≤ j) : t.mem j = s.mem j :=
      rest j (by have : l.out+n*2 = l.pending := rfl; omega)
    refine ⟨t,⟨cost+2,by omega,.branch_neg (test.trans (by simp)) run⟩,
      ⟨next,Stack.Records.keep st (Frame.saved go 17 (by decide)) ?_,data⟩,fun j hj => keep j (by omega)⟩
    exact fun j _ hi => keep j (.inl (hi.trans_le (stack_end (l := l) (xs := xs) next)))
  | split x y flag sub right dl dr base zero mask =>
    have hs : Worklist.Fits Region.remaining l.depth (x::y::xs) := next
    have positive : 1 < 2^w := by
      have := hs.length
      have := stack_room room hs
      rw [extent,List.length_cons,List.length_cons] at this
      omega
    have test := wordLt_eval (Nat.two_pow_pos w) positive h.zero flag
    obtain ⟨u,first,data,cl,cr,rest⟩ := h.divide room sub right len base zero mask
    have tail : Pending l xs u :=
      Stack.Records.keep st (Frame.saved first 17 (by decide)) (fun j _ hi =>
        rest j (.inl ((hi.trans_le (stack_end (l := l) (xs := xs) hs.2.2)).trans_le le.2.1)))
    obtain ⟨t,push,out,fr⟩ := tail.pair e room hs data.one
      ((Frame.saved first 15 (by decide)).trans dl) ((Frame.saved first 20 (by decide)).trans dr) cl cr
    obtain ⟨cost,bound,run⟩ := first.seq push.within
    have final : Buffers l e (x::y::xs) ys t := data.keep (by
      intro i hi
      apply fr.reg
      simp at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (fun j lo _ => fr.mem j (by simp [Set.mem_Ico]; omega))
    rw [List.append_nil]
    refine ⟨t,⟨cost+1,by omega,.branch_pos (test.trans (by simp)) run⟩,⟨next,out,final⟩,?_⟩
    intro j hj
    exact (fr.mem j (by simp [Set.mem_Ico]; omega)).trans (rest j (by omega))

end GraphAlgorithms.Congestion.Network.Traversal
