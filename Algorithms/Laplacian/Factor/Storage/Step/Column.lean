import Algorithms.Laplacian.Factor.Storage.Step.Edit

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w f B r c : ℕ} {k : Fin n} {a : Store (n+1)} {s d t : D} {l : List (Edit n)}


abbrev Saved (i : Reg) := Spare i ∧ i ≠ 3

theorem Column.keep (h : Column a k r c f B s) (sep : r + degree a.edges k.succ ≤ c)
    (bound : c+degree a.edges k.succ ≤ f) (same : ∀ j, Saved j → t.regs j = s.regs j)
    (mem : Outside s t (dst f) (3*B)) : Column a k r c f B t := by
  obtain ⟨z,o,len,rows,cols,vals,sum,index,wt,lab,labels,weights,pos⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun i => ?_,fun i => ?_,pos⟩
  all_goals first | (rwa [same _ (by decide)])
                  | (rw [mem _ (by unfold dst; omega)]; first | exact labels i | exact weights i)

def emit : Block := .seq (loadAt 9 13 16 3) (.branch (belowLength 0 9) write .skip)

theorem emit_spec (h : Column a k r c f B s) (table : Edits f B l s)
    (count : s.regs 8 = .inl l.length) (j : Fin (degree a.edges k.succ))
    (cur : s.regs 3 = .inl j.val) (cap : l.length < B)
    (space : r+degree a.edges k.succ ≤ c) (sep : c+degree a.edges k.succ ≤ f)
    (fit : piv f B < 2^w) (wide : n+1 < 2^w) :
    let next := l ++ (copyOp a k j).toList
    ∃ t, ExecWithin w emit s t 14 ∧ t.regs 8 = .inl next.length ∧ Edits f B next t ∧
      (∀ i, Spare i → t.regs i = s.regs i) ∧ Outside s t (dst f) (3*B) := by
  let x := endpoint a.edges k.succ j
  have bound := x.isLt.trans wide
  let u := (s.set 13 (.inl (r+j.val))).set 9 (.inl x.val)
  have get : Exec w (loadAt 9 13 16 3) s u 2 := exec_loadWordAt h.lab cur
    (by unfold piv val src dst at fit; omega) bound (h.labels j)
  have keep (i : Reg) (hi : Spare i) : u.regs i = s.regs i := by
    simp [u,Data.set,hi.2.1,hi.2.2.2]
  have cmp := wordLt_eval (Nat.two_pow_pos w) bound ((keep 0 (by decide)).trans h.zero)
    (rfl : u.regs 9 = .inl x.val)
  by_cases z : x = 0
  · have no : ¬0 < x.val := by simp [z]
    simp only [copyOp,show endpoint a.edges k.succ j = 0 from z,dite_eq_left,Option.toList_none,
      List.append_nil]
    exact ⟨u,⟨2+2,by decide,get.seq (.branch_neg (cmp.trans (by simp [no])) .skip)⟩,
      count,⟨table.row,table.col,table.weight⟩,keep,fun _ _ => rfl⟩
  have pos : 0 < x.val := Nat.pos_of_ne_zero (fun eq => z (Fin.ext eq))
  have hu := h.keep (t := u) space sep (fun i hi => keep _ hi.1) (fun _ _ => rfl)
  obtain ⟨t,run,num,out,same,mem⟩ := write_spec hu
    (l := l) ⟨table.row,table.col,table.weight⟩ count j cur rfl z cap sep fit wide
  simp only [copyOp,dite_eq_right (show endpoint a.edges k.succ j ≠ 0 from z),Option.toList_some,
    List.length_append,List.length_singleton]
  exact ⟨_,(get.seq (.branch_pos (cmp.trans (by simp [pos])) run)).within,num,out,
    fun i hi => (same i hi).trans (keep i hi),mem⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
