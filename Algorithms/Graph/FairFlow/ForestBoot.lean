import Algorithms.Graph.FairFlow.ForestInput

/-! Install the oriented-edge records. The scan leaves both the initial stack and the independent restart records unchanged. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

namespace ForestScan
open RAMLib.Algebraic RAMLib.Sequence Indexed.Transfers
variable [DecidableEq E]
variable {u z : D}

structure Header (G : Network V E) (a : ℕ) (u : D) : Prop where
  zero : u.regs 0 = .inl 0
  one : u.regs 1 = .inl 1
  dir : u.regs 2 = .inl (base a 9)
  stack : u.regs 3 = .inl (base a 10)
  top : u.regs 4 = .inl (base a 10+Fintype.card V)
  answer : u.regs 7 = .inl (base a 9)
  input : u.regs 19 = .inl (base a 14)
  limit : u.regs 20 = .inl (base a 14+(arcs G a).length)

omit [DecidableEq V] [DecidableEq E] in
theorem Raw.root (h : Raw G a u.mem) (v : V) :
    Record.Packed u (ForestScan.root a v) (rootRow v) := by
  have row := h.rows
  rw [blanks,stackOrder,List.reverse_reverse] at row
  have out := Record.atIndex (s := u) row (n := 6) (fun _ => rfl)
    (Fintype.equivFin V v).val (by rw [List.length_ofFn]; exact (Fintype.equivFin V v).isLt)
  rw [List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply] at out
  exact out

omit [DecidableEq V] [DecidableEq E] in
theorem Room.untouched (h : Room G w a) (j : ℕ) (lo : base a 10 ≤ j) (hi : j < base a 12) :
    j ∉ LinkTable.writes (dir (V := V) a) (node (E := E) a) := by
  rintro (⟨v,rfl⟩|⟨x,le,_⟩)
  · have : loc v < Fintype.card V := (Fintype.equivFin V v).isLt
    change 64+10*a ≤ 64+9*a+loc v at lo
    have := h.vertices
    omega
  exact hi.not_ge ((h.space.nodes x).1.trans le)

theorem boot_spec (fit : Room G w a) (h : Raw G a u.mem) (hdr : Header G a u) :
    ∃ z : D, ExecWithin w LinkTable.scan u z (Fintype.card (E × Bool)*30+2) ∧
      Discovery.Ready G.search (layout G a) ∅ (roots V E) (base a 9) [] z ∧
      Frame (M := real) (insert 19 LinkTable.work) (Set.Ico (base a 9) (base a 14)) u z := by
  have n := h.vertices
  have m := h.edges
  have bound := fit.fit
  have room : base a 14+(arcs G a).length < 2^w := by
    rw [arcs_length]
    change 64+14*a+14*Fintype.card E < 2^w
    omega
  obtain ⟨z,run,table,fr⟩ := LinkTable.scan_spec (key := G.parent) fit.space
    (pairedOrder_nodup _) h.heads hdr.one hdr.input hdr.limit le_rfl room h.data
  rw [pairedOrder_length] at run
  have keep (i : Fin 24) (lo : i.val < 8) : z.regs i = u.regs i := by
    exact fr.reg i (by simp [LinkTable.work]; omega)
  have link (x : Option (E × Bool)) :
      Stack.link (layout G a).addr (x.map Sum.inr) = Stack.link (node a) x := by
    cases x <;> rfl
  have len : (roots V E).length = Fintype.card V := by rw [roots,List.length_map,stackOrder_length]
  refine ⟨z,run,⟨⟨(keep _ (by decide)).trans hdr.zero,(keep _ (by decide)).trans hdr.one,
    (keep _ (by decide)).trans hdr.dir,(keep _ (by decide)).trans hdr.stack,?_⟩,?_,
    ⟨by rw [len]; exact (keep _ (by decide)).trans hdr.top,?_⟩,
    ⟨(keep _ (by decide)).trans hdr.answer,by intro i hi; simp at hi⟩,fit.layout.lo,le_rfl,?_⟩,
    fr.mono Set.Subset.rfl fit.space.range⟩
  · rintro (v|x)
    · change Record.Packed z (root a v) (rootRow v)
      apply (h.root v).frame
      intro j lo hi
      have : loc v < Fintype.card V := (Fintype.equivFin V v).isLt
      change 64+11*a+loc v*6 ≤ j at lo
      change j < 64+11*a+loc v*6+6 at hi
      exact fr.mem j (fit.untouched j (by change 64+10*a ≤ j; omega)
        (by change j < 64+12*a; omega))
    change Record.Packed z (node a x)
      (.inl (Stack.link (layout G a).addr ((Buckets.pointers G.parent
        (pairedOrder E) x).map Sum.inr)) :: fields G x)
    rw [link]
    exact table.nodes x (pairedOrder_mem _)
  · intro v
    rw [Discovery.lookup,ite_eq_right (by simp)]
    change z.mem (dir a v) = .inl (Stack.link (layout G a).addr ((G.adjacency v).map Sum.inr).head?)
    rw [List.head?_map,link]
    exact table.heads v
  · apply Stack.of_slice
    rw [roots,← List.map_reverse,List.map_map]
    apply Record.keepSlice h.stack
    intro j lo hi
    rw [(sizes V a).1] at hi
    exact fr.mem _ (fit.untouched j lo (by change 64+10*a+Fintype.card V > j at hi; change j < 64+12*a; omega))
  rw [len]
  change 64+10*a+Fintype.card V ≤ 64+11*a
  omega

end ForestScan
end GraphAlgorithms.Congestion.Network.Balance
