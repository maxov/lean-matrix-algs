import Algorithms.Graph.Congestion.Refinement
import Algorithms.Graph.Congestion.Theory.LeafLabels
import Algorithms.Machine.Algebraic.WordScatter

/-! Write a partition row from the records emitted by the terminal
regions of a recursion. The row has exactly the encoding consumed by
the suffix scan. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open RAMLib RAMLib.Sequence RAMLib.Algebraic Finset MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] {w p q n : ℕ} {s : D}
    (e : V ≃ Fin n) {l : BlockLabels V}

def labelWrites (l : BlockLabels V) : Cells :=
  l.writes.flatMap fun z => [.inl (e z.1).val,.inl (e z.2).val]

theorem labelWrites_eq (h : l.Covers univ) :
    labelWrites e l = (l.writes.map Prod.fst).flatMap
      (WordScatter.pair ℝ (fun x => (e x).val) (fun x => (e (l.name x)).val)) := by
  rw [labelWrites,List.flatMap_map]
  apply List.flatMap_congr
  intro z hz
  simp only [WordScatter.pair,h.value z hz]

def writeLabels : Block := WordScatter.scatter 3 1 6 4 8 9 10

theorem writeLabels_spec (h : l.Covers univ) (unit : s.regs 1 = .inl 1)
    (dest : s.regs 4 = .inl q) (start : s.regs 3 = .inl p) (stop : s.regs 6 = .inl (p+n*2))
    (before : q+n ≤ p) (room : p+n*2 < 2^w) (input : OutputsSlice s.mem p (labelWrites e l)) :
    ∃ t, ExecWithin w writeLabels s t (n*8+2) ∧
      OutputsSlice t.mem q (Refinement.row e l.name) ∧ t.regs 3 = .inl (p+n*2) ∧
      Kernel.Outside s t q n := by
  have len : (l.writes.map Prod.fst).length = n := by
    rw [List.length_map,h.length,card_univ,Fintype.card_congr e,Fintype.card_fin]
  rw [labelWrites_eq e h] at input
  obtain ⟨t,go,out,last,fr⟩ := WordScatter.scatter_spec (s := s) (q := q) (p := p)
    (loc := fun x => (e x).val) (val := fun x => (e (l.name x)).val)
    (xs := l.writes.map Prod.fst) (index := 8) (src := 9) (tmp := 10)
    (fun _ _ eq => e.injective (Fin.ext eq))
    (fun x => by have := (e x).isLt; omega)
    (fun x => (e (l.name x)).isLt.trans (by omega : n < 2^w))
    dest start unit (by rw [len]; exact stop) (by rw [len]; exact room) input (by decide)
  rw [len] at go last
  refine ⟨t,go,(Refinement.row_at e).mpr ?_,last,?_⟩
  · intro i
    have mem := h.keys.mem_iff.mpr (mem_toList.mpr (mem_univ (e.symm i)))
    simpa only [Equiv.apply_symm_apply,labels] using out _ mem
  intro j hj
  apply fr.mem
  rintro ⟨x,_,rfl⟩
  change q+(e x).val < q ∨ q+n ≤ q+(e x).val at hj
  omega


namespace Network
variable {E : Type} [DecidableEq V] [Fintype E] [FairRoutine V E]
    (G : Network V E) (b c : ℕ)

/-- Install the next generated row after the prior rows. Only the new
row changes. The visit list in the logical record is used for accounting. -/
theorem write_level (r : Record V) (tape : Fin (depth b) → Draw V b c)
    (unit : s.regs 1 = .inl 1) (dest : s.regs 4 = .inl (q+r.1.length*n))
    (start : s.regs 3 = .inl p) (stop : s.regs 6 = .inl (p+n*2))
    (before : q+r.1.length*n+n ≤ p) (room : p+n*2 < 2^w)
    (prev : OutputsSlice s.mem q (r.1.flatMap (Refinement.row e)))
    (input : OutputsSlice s.mem p (labelWrites e (G.levelLabels b c r.1 tape))) :
    ∃ t, ExecWithin w writeLabels s t (n*8+2) ∧
      OutputsSlice t.mem q ((G.advance b c r tape).1.flatMap (Refinement.row e)) ∧
      t.regs 3 = .inl (p+n*2) ∧ Kernel.Outside s t (q+r.1.length*n) n := by
  have covered := (G.leafLabels_root r.1 b c vertexOrder vertexOrder_perm tape).1
  obtain ⟨t,go,row,last,rest⟩ := writeLabels_spec e covered unit dest start stop before room input
  refine ⟨t,go,?_,last,rest⟩
  rw [advance,List.flatMap_append,List.flatMap_singleton]
  have len : (r.1.flatMap (Refinement.row e)).length = r.1.length*n :=
    Algebraic.Record.cells_length _ (Refinement.row_length e) _
  refine joinSlices (Algebraic.Record.keepSlice prev ?_) (by rw [len]; exact row)
  intro j _ hi
  rw [len] at hi
  exact rest j (.inl hi)

end Network

end GraphAlgorithms.Congestion
