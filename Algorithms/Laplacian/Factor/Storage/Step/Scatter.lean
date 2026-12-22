import Algorithms.Laplacian.Factor.Storage.Step.Batch

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {M w n q : ℕ} {s t : D} {x : Arena (n+1) M} {a : Store (n+1)} {k : Fin (n+1)}
  {V dead : Finset (Fin (n+1))} {H : Bag (n+1)} {supply : Supply (n+1) M}
  {v : Fin q → Fin (n+1)}

def restore : Block :=
  .seq (.op (.copy 2 18)) <|
  .seq (.op (.alu .wordSub 4 ![20,23])) (.op (.alu .wordSub 4 ![4,23]))

theorem restore_spec (h : Header x s) (left : s.regs 18 = .inl q)
    (hq : q ≤ n+1) (fit : x.high < 2^w) :
    ∃ t, Exec w restore s t 3 ∧ t.regs 2 = .inl q ∧ t.regs 4 = .inl x.pool := by
  have eq := x.layout
  exact ⟨_,thenDo 2 (exec_copy left (by omega)) <|
    thenDo 1 (back (i := x.flags) (j := n+1) (by exact h.lengths) (by exact h.dim) (by omega))
      (back (i := x.pool) (j := n+1) rfl (by exact h.dim) (by omega)),rfl,rfl⟩

def commit : Block := .seq scatter restore

theorem commit_spec {b : Star (n+1)} {d : D}
    (h : Header x s) (left : s.regs 18 = .inl q) (len : s.regs 2 = .inl b.input.n)
    (out : Clique.Result b x.scratch d s)
    (rows : Rows ((n+1)*M) x.rows H s) (cap : H.length+b.input.n ≤ (n+1)*M)
    (hq : q ≤ n+1) (le : b.input.n ≤ M) (fit : x.high < 2^w) :
    ∃ t, ExecWithin w commit s t (33*b.input.n+3+3) ∧
      Header x t ∧ t.regs 2 = .inl q ∧ t.regs 4 = .inl x.pool ∧
      Rows ((n+1)*M) x.rows (H ++ List.ofFn b.edge) t ∧
      Outside s t x.rows (x.ends-x.rows) := by
  have eq := x.layout
  have low : stop x.rows (n+1) ((n+1)*M) ≤ x.scratch := by omega
  have big : x.scratch+4*b.input.n+3 < 2^w := by omega
  clear eq
  have endFit (p d : ℕ) (hi : p+4*d+3 < 2^w) : Clique.third p d + d < 2^w := by
    unfold Clique.third Clique.second Clique.first; omega
  obtain ⟨u,run,stored,keep,mem⟩ := scatter_spec (E := b.edge) h.toPointers rows len
    out.left out.right out.values out.data cap (low.trans (Nat.le_succ_of_le (Nat.le_add_right _ _)))
    (Nat.le_succ _) (Nat.le_succ _) (endFit _ _ big)
  have hu := h.keep (t := u) (fun j hj =>
    keep j ((show ∀ j : Reg, HighReg j → Stable j by decide) j hj))
  obtain ⟨t,ret,size,ptr⟩ := restore_spec hu ((keep 18 (by decide)).trans left) hq fit
  have f := Frame.scratch ret.within {2,4} (by decide)
  refine ⟨_,run.seq ret.within,hu.keep (fun j hj => f.reg j ?_),size,ptr,
    stored.keep ?_ (fun _ _ _ => congrFun f.mem_eq _),
    fun i hi => (congrFun f.mem_eq _).trans (mem i hi)⟩
  · exact (show ∀ j : Reg, HighReg j → j ∉ ({2,4} : Set Reg) by decide) _ hj
  rw [List.length_append,List.length_ofFn]
  exact cap

end
end GraphAlgorithms.Elim.Incidence.Machine
