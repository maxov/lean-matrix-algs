import Algorithms.Graph.Congestion.RegionStack

/-! Storage for the traversal. Each vertex is either in a completed
group or in the pending array. This accounts for both cursors and
allows a split to reuse the space occupied by the current region. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [DecidableEq V] [Fintype V] {b k n w : ℕ} {s t : D}
  {l : Layout n} {x y : Region V b k} {xs : List (Region V b k)}
  {ys : List (V × List V)} {e : V ≃ Fin n}

def queue (e : V ≃ Fin n) (xs : List (Region V b k)) :=
  xs.flatMap (fun x => vertices e x.vertices)

def stream (e : V ≃ Fin n) (ys : List (V × List V)) := ys.flatMap (GroupStream.input e)

theorem queue_cons : queue e (x::xs) = vertices e x.vertices ++ queue e xs := rfl

theorem queue_length : (queue e (x::xs)).length = x.vertices.card+(queue e xs).length := by
  rw [queue_cons,List.length_append,vertices_length]

omit [DecidableEq V] [Fintype V] in
theorem stream_append {zs : List (V × List V)} :
    stream e (ys ++ zs) = stream e ys ++ stream e zs := List.flatMap_append

structure Fixed (l : Layout n) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  base : s.regs 16 = .inl l.base
  tmp : s.regs 18 = .inl l.tmp

structure Buffers (l : Layout n) (e : V ≃ Fin n) (xs : List (Region V b k))
    (ys : List (V × List V)) (s : D) : Prop extends Fixed l s where
  mass : GroupStream.size ys + (queue e xs).length = n
  src : s.regs 14 = .inl (l.pending+GroupStream.size ys)
  dst : s.regs 19 = .inl (l.out+(stream e ys).length)
  input : OutputsSlice s.mem (l.pending+GroupStream.size ys) (queue e xs)
  output : OutputsSlice s.mem l.out (stream e ys)

theorem Buffers.prefix (h : Buffers l e xs ys s) : l.out+(stream e ys).length ≤ l.pending :=
  Nat.add_le_add_left ((GroupStream.bounds e ys).1.trans
    (Nat.mul_le_mul_right 2 ((Nat.le_add_right ..).trans_eq h.mass))) _

theorem Buffers.active (h : Buffers l e (x::xs) ys s) :
    l.pending+GroupStream.size ys+x.vertices.card ≤ l.mask := by
  have mass := h.mass
  rw [queue_length] at mass
  unfold Layout.mask
  omega

theorem Buffers.head (h : Buffers l e (x::xs) ys s) :
    OutputsSlice s.mem (l.pending+GroupStream.size ys) (vertices e x.vertices) ∧
    OutputsSlice s.mem (l.pending+GroupStream.size ys+x.vertices.card) (queue e xs) := by
  have src := h.input
  rw [queue_cons] at src
  simpa only [vertices_length] using splitCells src

theorem Buffers.keep (h : Buffers l e xs ys s)
    (reg : ∀ i : Reg, i ∈ ([0,1,14,16,18,19] : List Reg) → t.regs i = s.regs i)
    (mem : ∀ j, l.out ≤ j → j < l.mask → t.mem j = s.mem j) :
    Buffers l e xs ys t := by
  have lo : l.out ≤ l.pending := Nat.le_add_right ..
  have hi : l.pending ≤ l.mask := Nat.le_add_right ..
  have sz := h.mass
  have front := h.prefix
  refine ⟨⟨(reg 0 (by decide)).trans h.zero,(reg 1 (by decide)).trans h.one,
    (reg 16 (by decide)).trans h.base,(reg 18 (by decide)).trans h.tmp⟩,sz,
    (reg 14 (by decide)).trans h.src,(reg 19 (by decide)).trans h.dst,
    Algebraic.Record.keepSlice h.input ?_,Algebraic.Record.keepSlice h.output ?_⟩
  · intro j a b
    exact mem j (by omega) (by unfold Layout.mask; omega)
  exact fun j a b => mem j a (by omega)

def leafGroups (A : Finset V) := (Sequence.BlockLabels.leaf (vertexOrder A)).groups

theorem completed (A : Finset V) :
    GroupStream.size (ys ++ leafGroups A) = GroupStream.size ys + A.card := by
  rw [GroupStream.size,List.flatMap_append,List.length_append]
  exact congrArg (_ + ·) (Sequence.BlockLabels.leaf_covers (vertexOrder_perm A)).length

theorem Buffers.finish (h : Buffers l e (x::xs) ys s) (room : l.Fits w)
    (len : s.regs 2 = .inl x.vertices.card) :
    ∃ t, ExecWithin w GroupStream.appendGroup s t (x.vertices.card*7+10) ∧
      Buffers l e xs (ys ++ leafGroups x.vertices) t ∧
      Kernel.Outside s t l.out (n*2) := by
  have mass := h.mass
  rw [queue_length] at mass
  have sz := completed (ys := ys) x.vertices
  have live := h.active
  have le := room.bounds
  unfold Layout.Fits at room
  have space : l.out+(stream e ys).length + (GroupStream.pack e (vertexOrder x.vertices)).length ≤
      l.pending := by
    have cap := (GroupStream.bounds e (ys ++ leafGroups x.vertices)).1
    rw [sz,List.flatMap_append,List.length_append] at cap
    change l.out+(stream e ys).length+(stream e (leafGroups x.vertices)).length ≤ l.out+n*2
    unfold stream
    omega
  have length : (vertexOrder x.vertices).length = x.vertices.card :=
    (vertexOrder_perm _).length_eq.trans (length_toList _)
  obtain ⟨t,go,src,dst,out,fr⟩ := GroupStream.appendGroup_spec (w := w) e (vertexOrder x.vertices)
    h.zero h.one (by rw [length]; exact len) h.src h.dst (by omega) (by rw [length]; omega)
    (space.trans (Nat.le_add_right ..)) h.head.1
  rw [length] at go src
  have rest : Kernel.Outside s t l.out (n*2) := by
    intro j hj
    unfold Layout.pending at space
    exact fr j (by omega)
  refine ⟨t,go,⟨⟨(Frame.saved go 0 (by decide)).trans h.zero,(Frame.saved go 1 (by decide)).trans h.one,
    (Frame.saved go 16 (by decide)).trans h.base,(Frame.saved go 18 (by decide)).trans h.tmp⟩,
    by rw [sz]; omega,by rw [sz,← Nat.add_assoc]; exact src,?_,?_,?_⟩,rest⟩
  · rw [stream_append,List.length_append,← Nat.add_assoc]
    exact dst
  · rw [sz,← Nat.add_assoc]
    exact Algebraic.Record.keepSlice h.head.2 (fun j lo _ => fr j (.inr (by omega)))
  rw [stream_append]
  exact joinSlices (Algebraic.Record.keepSlice h.output (fun j _ hi => fr j (.inl hi))) out

theorem Buffers.divide {a r : Region V b k} (h : Buffers l e (a::xs) ys s) (room : l.Fits w)
    (sub : x.vertices ⊆ a.vertices) (right : r.vertices = a.vertices \ x.vertices)
    (len : s.regs 2 = .inl a.vertices.card) (base : s.regs 6 = .inl l.mask)
    (zero : s.regs 11 = .inr 0)
    (mask : ∀ v ∈ a.vertices, s.mem (l.mask+(e v).val) = .inr (if v ∈ x.vertices then 1 else 0)) :
    ∃ t, ExecWithin w repack s t (a.vertices.card*27+16) ∧
      Buffers l e (x::r::xs) ys t ∧ t.regs 22 = .inl x.vertices.card ∧
      t.regs 21 = .inl r.vertices.card ∧
      ∀ j, j < l.pending ∨ l.limit ≤ j → t.mem j = s.mem j := by
  have mass := h.mass
  rw [queue_length] at mass
  have live := h.active
  have le := room.bounds
  have size := card_sdiff_add_card_eq_card sub
  have stop : l.tmp+a.vertices.card < 2^w :=
    lt_of_le_of_lt (Nat.add_le_add_left (by omega : a.vertices.card ≤ n) _) room
  obtain ⟨t,go,leftCount,rightCount,out,frame⟩ :=
    repack_spec e sub h.one base zero mask h.src len h.tmp le_rfl (by omega) stop h.head.1
  rw [← right] at rightCount out size
  have rest (j) (g : j < l.pending ∨ l.limit ≤ j) : t.mem j = s.mem j := by
    unfold Layout.limit at g
    exact frame j (by omega) (by omega)
  refine ⟨t,go,⟨⟨(Frame.saved go 0 (by decide)).trans h.zero,(Frame.saved go 1 (by decide)).trans h.one,
    (Frame.saved go 16 (by decide)).trans h.base,(Frame.saved go 18 (by decide)).trans h.tmp⟩,
    by rw [queue_length,queue_length]; omega,(Frame.saved go 14 (by decide)).trans h.src,
    (Frame.saved go 19 (by decide)).trans h.dst,?_,Algebraic.Record.keepSlice h.output
      (fun j _ hi => rest j (.inl (hi.trans_le h.prefix)))⟩,leftCount,rightCount,rest⟩
  rw [queue_cons,queue_cons,← List.append_assoc]
  apply joinSlices out
  rw [List.length_append,vertices_length,vertices_length,Nat.add_comm x.vertices.card,size]
  apply Algebraic.Record.keepSlice h.head.2
  intro j lo hi
  have eq : l.pending+n = l.mask := rfl
  exact frame j (.inr lo) (.inl (by omega))

end GraphAlgorithms.Congestion.Network.Traversal
