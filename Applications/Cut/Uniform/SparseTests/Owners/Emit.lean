import Applications.Cut.Uniform.SparseTests.Owners.Push

namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m q k w b : ℕ} {s t : D} {src dst : Fin m → Fin n}
    {f : Fin k → Fin n → Option (Fin q)}

variable {l : Pairs m q} {e : Fin m} {a b : Option (Fin q)}

def maybe (r : Reg) : Block :=
  .branch (belowLength r 17) (.seq (.op (.alu .wordAdd 11 ![14,r])) push) .skip

theorem code_lt (a : Option (Fin q)) (space : Space n m k q w) : (code a).val < 2^w := by
  have := space.tests
  omega

theorem maybe_spec {r : Reg} (h : Slots n m k q s) (old : Stored n k l s)
    (edge : s.regs 15 = .inl e.val) (owner : s.regs r = .inl (code a).val)
    (cap : l.length < capacity m k) (space : Space n m k q w) :
    ∃ t, ExecWithin w (maybe r) s t 7 ∧ Stored n k (l++a.toList.map (send e)) t ∧
      (∀ i, Fixed i → t.regs i = s.regs i) ∧ (∀ i, i < start n m k ∨ limit n m k ≤ i → t.mem i = s.mem i) := by
  have wide := space.tests
  have test := wordLt_eval (code_lt a space) (by omega : q < 2^w) owner h.tests
  cases a with
  | none =>
    rw [Option.toList_none,List.map_nil,List.append_nil]
    exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by simp [code])) .skip⟩,
      old,fun _ _ => rfl,fun _ _ => rfl⟩
  | some j =>
    let u := s.set 11 (.inl (m+j.val))
    have add := exec_wordAdd (dst := 11) (v := j.val) h.edges owner (by omega : m+j.val < 2^w)
    have args : Slots n m k q u := h.keep (fun i hi => by
      simp [u,Data.set,show i ≠ 11 by rintro rfl; revert hi; decide])
    obtain ⟨t,run,out,keep,rest⟩ := push_spec (s := u) (e := e) args (old.keep rfl rfl) (.inr j)
      rfl edge cap space
    exact ⟨_,⟨7,le_rfl,.branch_pos (test.trans (by simp [code])) (add.seq run)⟩,
      out,fun i hi => (keep i hi).trans (by simp [u,Data.set,hi.2.1]),rest⟩

def both : Block := .branch (.test .wordEq ![8,9]) .skip (.seq (maybe 8) (maybe 9))

theorem both_spec (h : Slots n m k q s) (old : Stored n k l s)
    (edge : s.regs 15 = .inl e.val) (x : s.regs 8 = .inl (code a).val)
    (y : s.regs 9 = .inl (code b).val) (cap : l.length+2 ≤ capacity m k)
    (space : Space n m k q w) :
    ∃ t, ExecWithin w both s t 16 ∧ Stored n k (l++(emit a b).map (send e)) t ∧
      (∀ i, Fixed i → t.regs i = s.regs i) ∧ (∀ i, i < start n m k ∨ limit n m k ≤ i → t.mem i = s.mem i) := by
  have test : (Cond.test (M := real) .wordEq ![8,9]).eval w s = some (decide (a = b)) := by
    simp [Cond.eval,real,model,evalTest,admissible,Fin.forall_fin_two,x,y,
      code_lt a space,code_lt b space,← Fin.ext_iff,inject.eq_iff]
  by_cases eq : a = b
  · simp only [emit,eq,ite_true,List.map_nil,List.append_nil]
    exact ⟨s,⟨1,by decide,.branch_pos (test.trans (by simp [eq])) .skip⟩,
      old,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨d,first,stored,kp,rest⟩ := maybe_spec h old edge x (by omega) space
  have hd := h.keep (t := d) (fun i hi => kp _ (by
    unfold Fixed
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> revert hi <;> decide))
  obtain ⟨t,second,out,same,low⟩ := maybe_spec hd stored ((kp 15 (by decide)).trans edge)
    ((kp 9 (by decide)).trans y) (by cases a <;> simp <;> omega) space
  rw [emit,ite_eq_right eq,List.map_append,← List.append_assoc]
  exact ⟨_,.branch_neg (test.trans (by simp [eq])) (first.seq second),out,
    fun i hi => (same _ hi).trans (kp _ hi),fun i hi => (low _ hi).trans (rest _ hi)⟩

end
end UniformCut.SparseTests.Owners
