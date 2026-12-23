import Applications.Cut.Uniform.SparseTests.Owners.Emit

namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m q k w b : ℕ} {s t : D} {src dst : Fin m → Fin n}
    {f : Fin k → Fin n → Option (Fin q)}

variable {l : Pairs m q} {e : Fin m}

def lookup : Block :=
  .seq (.op (.alu .wordSub 20 ![21,1])) <| .seq (.op (.alu .wordMul 20 ![7,20])) <|
  .seq (.op (.alu .wordAdd 20 ![6,20])) <| .seq (loadAt 8 10 4 15) <|
  .seq (loadAt 8 10 20 8) <| .seq (loadAt 9 10 5 15) (loadAt 9 10 20 9)

theorem lookup_spec (h : Slots n m k q s) (g : DataAt src dst f s) (j : Fin k)
    (edge : s.regs 15 = .inl e.val) (level : s.regs 21 = .inl j.succ.val)
    (space : Space n m k q w) :
    ∃ t, Exec w lookup s t 11 ∧ t.regs 8 = .inl (code (f j (src e))).val ∧
      t.regs 9 = .inl (code (f j (dst e))).val := by
  have pos : j.succ.val < 2^w := j.succ.isLt.trans space.width
  have lt : table m+k*n < 2^w := by
    have := space.room
    unfold limit columns start at this; omega
  have sep : 1+m ≤ table m ∧ COO.columns m+m ≤ table m := by
    unfold table fields COO.columns; omega
  have load (v : Fin n) : table m+n*j.val+v.val < 2^w ∧
      s.mem (table m+n*j.val+v.val) = .inl (code (f j v)).val := by
    rw [Nat.add_assoc,Nat.add_comm (n*j.val)]
    refine ⟨(Nat.add_lt_add_left (Dense.offset_lt j v) (table m)).trans lt,?_⟩
    exact (g.labels (finProdFinEquiv (j,v))).trans (congrArg (fun a : Fin (q+1) => Sum.inl (β := ℝ) a.val) (get_flat (f := f) j v))
  have bound := (load (src e)).1
  unfold lookup
  exact ⟨_,thenDo 10 (exec_wordSub level h.one pos (by simp)) <|
    thenDo 9 (exec_wordMul (i := n) (j := j.val) (by exact h.dim) rfl space.dim
      (j.isLt.trans (Nat.lt_of_le_of_lt (Nat.le_succ k) space.width)) (by omega)) <|
    thenDo 8 (exec_wordAdd (u := table m) (v := n*j.val) (by exact h.table) rfl (by omega)) <|
    thenDo 6 (exec_loadWordAt (a := 1) (i := e.val) (by exact h.src) (by exact edge)
      (by omega) ((src e).isLt.trans space.dim) (g.row e)) <|
    thenDo 4 (exec_loadWordAt (a := table m+n*j.val) (i := (src e).val) rfl rfl
      bound (code_lt _ space) (load (src e)).2) <|
    thenDo 2 (exec_loadWordAt (a := COO.columns m) (i := e.val) (by exact h.dst) (by exact edge)
      (by omega) ((dst e).isLt.trans space.dim) (g.col e))
      (exec_loadWordAt (a := table m+n*j.val) (i := (dst e).val) rfl rfl
        (load (dst e)).1 (code_lt _ space) (load (dst e)).2),rfl,rfl⟩

def select : Block :=
  .branch (belowLength 21 1) (.seq (.op (.copy 11 15)) push) (.seq lookup both)

theorem select_spec (h : Slots n m k q s) (g : DataAt src dst f s)
    (old : Stored n k l s) (edge : s.regs 15 = .inl e.val) (j : Fin (k+1))
    (level : s.regs 21 = .inl j.val) (cap : l.length+2 ≤ capacity m k)
    (space : Space n m k q w) :
    ∃ t, ExecWithin w select s t 29 ∧ Stored n k (l++atLevel src dst f e j) t ∧
      Slots n m k q t ∧ DataAt src dst f t ∧ t.regs 3 = s.regs 3 ∧
      ∀ i, limit n m k ≤ i → t.mem i = s.mem i := by
  have wide := space.tests
  have ne (i : Reg) (hi : Live i) : Fixed i := by
    unfold Fixed
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> revert hi <;> decide
  have test := wordLt_eval (j.isLt.trans space.width)
    ((Nat.le_add_left 1 k).trans_lt space.width) level h.one
  cases j using Fin.cases with
  | zero =>
    let u := s.set 11 (.inl e.val)
    have move := exec_copy (dst := 11) edge (by omega : e.val < 2^w)
    have fixed (i : Reg) (hi : Fixed i) : u.regs i = s.regs i := by simp [u,Data.set,hi.2.1]
    have d := h.keep (t := u) (fun i hi => fixed i (ne i hi))
    obtain ⟨t,run,out,keep,rest⟩ := push_spec (s := u) (e := e) d (old.keep rfl rfl)
      (.inl e) rfl edge (by omega) space
    exact ⟨_,⟨7,by decide,.branch_pos (test.trans (by simp)) (move.seq run)⟩,out,
      d.keep (fun i hi => keep _ (ne i hi)),g.keep (fun i hi => rest i (.inl hi)),
      keep 3 (by decide),fun i hi => rest i (.inr hi)⟩
  | succ j =>
    obtain ⟨d,get,x,y⟩ := lookup_spec h g j edge level space
    have fr := Frame.scratch get.within {8,9,10,20} (by decide)
    have hd := h.keep (t := d) (fun i hi => fr.reg _ (by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl|rfl|rfl) <;> revert hi <;> decide))
    obtain ⟨t,run,out,keep,rest⟩ := both_spec hd
      (old.keep (fr.reg 16 (by decide)) fr.mem_eq) ((fr.reg 15 (by decide)).trans edge) x y cap space
    exact ⟨_,.branch_neg (test.trans (by simp)) (get.within.seq run),out,
      hd.keep (fun i hi => keep _ (ne i hi)),
      g.keep (fun i hi => (rest _ (.inl hi)).trans (fr.mem _ (by simp))),
      (keep 3 (by decide)).trans (fr.reg 3 (by decide)),
      fun i hi => (rest _ (.inr hi)).trans (fr.mem _ (by simp))⟩

end
end UniformCut.SparseTests.Owners
