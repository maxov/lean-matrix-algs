import Algorithms.Laplacian.Factor.Storage.Step.Column

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w f B r c : ℕ} {k : Fin n} {a : Store (n+1)} {s d t : D} {l : List (Edit n)}


def emitAll : Block :=
  .seq (.op (.const 3 (.word 0))) <|
  .loop (belowLength 3 2) (.seq emit (.op (.alu .wordAdd 3 ![3,1])))

theorem emitAll_spec (h : Column a k r c f B s) (table : Edits f B l s)
    (count : s.regs 8 = .inl l.length) (cap : l.length+degree a.edges k.succ ≤ B)
    (space : r+degree a.edges k.succ ≤ c) (sep : c+degree a.edges k.succ ≤ f)
    (fit : piv f B < 2^w) (wide : n+1 < 2^w) :
    let next := l ++ rawColumn a k
    ∃ t, ExecWithin w emitAll s t (3+17*degree a.edges k.succ) ∧
      t.regs 8 = .inl next.length ∧ Edits f B next t ∧
      (∀ i, Saved i → t.regs i = s.regs i) ∧ Outside s t (dst f) (3*B) := by
  let m := degree a.edges k.succ
  let L := List.finRange m
  let ops (i : ℕ) := l ++ (L.take i).filterMap (copyOp a k)
  let I (i : ℕ) (d : D) := d.regs 3 = .inl i ∧ d.regs 8 = .inl (ops i).length ∧
    Edits f B (ops i) d ∧ (∀ j, Saved j → d.regs j = s.regs j) ∧ Outside s d (dst f) (3*B)
  have init : I 0 (s.set 3 (.inl 0)) := by
    simp only [I,ops,List.take_zero,List.filterMap_nil,List.append_nil]
    exact ⟨rfl,count,⟨table.row,table.col,table.weight⟩,
      fun j hj => Function.update_of_ne hj.2 _ _,fun _ _ => rfl⟩
  let body : Block := .seq emit (.op (.alu .wordAdd 3 ![3,1]))
  have bound : m < 2^w := by unfold piv val src dst at fit; omega
  have step (i d) (z : I i d) (hi : i < m) :
      ∃ t, ExecWithin w body d t 15 ∧ I (i+1) t := by
    obtain ⟨idx,num,data,same,mem⟩ := z
    have room : (ops i).length < B := by
      unfold ops
      rw [List.length_append]
      have le := List.length_filterMap_le (copyOp a k) (L.take i)
      rw [List.length_take] at le
      omega
    have hd := h.keep space sep same mem
    obtain ⟨u,run,len,out,keep,rest⟩ := emit_spec hd data num ⟨i,hi⟩ idx room space sep fit wide
    have inc := exec_wordAdd (dst := 3) ((keep 3 (by decide)).trans idx)
      ((keep 1 (by decide)).trans hd.one) (by omega : i+1 < 2^w)
    have eq : ops (i+1) = ops i ++ (copyOp a k ⟨i,hi⟩).toList := by
      unfold ops
      rw [List.take_succ_eq_append_getElem (show i < L.length by simpa [L]),
        List.filterMap_append,← List.append_assoc]
      simp only [L,List.getElem_finRange,List.filterMap_cons,List.filterMap_nil]
      rw [show Fin.cast (List.length_finRange (n := m)) (⟨i,by simpa [L]⟩ : Fin (List.finRange m).length) =
        (⟨i,hi⟩ : Fin m) from Fin.ext rfl]
      cases copyOp a k ⟨i,hi⟩ <;> rfl
    refine ⟨_,run.seq inc.within,?_⟩
    simp only [I,eq]
    exact ⟨rfl,len,⟨out.row,out.col,out.weight⟩,fun j hj =>
      (Function.update_of_ne hj.2 _ _).trans ((keep j hj.1).trans (same j hj)),
      fun j hj => (rest j hj).trans (mem j hj)⟩
  obtain ⟨t,run,_,num,out,keep,mem⟩ := scan 3 2 bound I
    (fun _ _ z => ⟨z.1,(z.2.2.2.1 2 (by decide)).trans h.len⟩) init step
  have full : ops m = l ++ rawColumn a k := by
    unfold ops
    rw [List.take_of_length_le (by simp [L])]
    rfl
  rw [full] at num out
  rw [show 3+17*degree a.edges k.succ = 1+(m*(15+2)+2) by omega]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq run,num,out,keep,mem⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
