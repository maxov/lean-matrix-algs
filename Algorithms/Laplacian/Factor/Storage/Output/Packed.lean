import Algorithms.Laplacian.Factor.Storage.Output.Layout

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w f B r c : ℕ} {k : Fin n} {a : Store (n+1)} {s d t : D} {l : List (Edit n)}


open Finset
variable {M : ℕ} {V : Finset (Fin (n+1))}

structure Packed (V : Finset (Fin (n+1))) (a : Store (n+1)) (f B : ℕ) (s : D) : Prop where
  nn : ∀ i, 0 ≤ a.diag i
  zero : ∀ i ∈ V, a.diag i = 0
  pivot : ∀ i : Fin n, i.succ ∉ V → s.mem (piv f B+i.val) = .inr (2*a.diag i.succ)
  ops : ∃ l : List (Edit n), Table f B l s ∧ l.length ≤ a.draws ∧
    MatrixAlgorithms.SparseFactor.run l = MatrixAlgorithms.SparseFactor.run (a.ops.filterMap project)

theorem Packed.keep (h : Packed V a f B s) (cap : a.draws ≤ B)
    (mem : ∀ i, f ≤ i → i < piv f B+n → t.mem i = s.mem i) : Packed V a f B t := by
  obtain ⟨l,tab,sz,eq⟩ := h.ops
  have hi : piv f B = f+1+B+B+B := rfl
  refine ⟨h.nn,h.zero,fun i hi => (mem _ (by omega) (by omega)).trans (h.pivot i hi),
    l,⟨(mem f le_rfl (by omega)).trans tab.count,?_⟩,sz,eq⟩
  constructor
  · intro i
    rw [mem _ (by unfold dst; omega) (by unfold dst; omega)]
    exact tab.data.row i
  · intro i
    rw [mem _ (by unfold src dst; omega) (by unfold src dst; omega)]
    exact tab.data.col i
  intro i
  rw [mem _ (by unfold val src dst; omega) (by unfold val src dst; omega)]
  exact tab.data.weight i

theorem output_spec (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (dim : s.regs 23 = .inl (n+1)) (size : s.regs 19 = .inl M)
    (lab : s.regs 16 = .inl r) (wt : s.regs 15 = .inl c)
    (chosen : s.regs 18 = .inl k.succ.val) (buf : Buffer k.succ r c (star a.edges k.succ) s)
    (hk : k.succ ∈ V) (h : Packed V a (c+M) B s) (cap : a.draws+degree a.edges k.succ ≤ B)
    (space : r+M ≤ c) (le : a.edges.length ≤ M)
    (eq : B = (n+1)*M) (fit : piv (c+M) B+(n+1) < 2^w)
    (tape : Tape (degree a.edges k.succ)) :
    ∃ t, ExecWithin w output s t (16+17*degree a.edges k.succ) ∧
      Packed (V.erase k.succ) (a.step k.succ tape) (c+M) B t ∧
      (∀ i, Unchanged i → t.regs i = s.regs i) ∧ Outside s t (c+M) (1+3*B+n) := by
  obtain ⟨l,tab,sz,same⟩ := h.ops
  obtain ⟨u,init,col,num,b⟩ := locate_spec zero one dim size lab wt chosen buf
    (h.zero _ hk) tab (by omega) eq fit
  have fr := Frame.scratch init.within {i | 4 ≤ i.val ∧ i.val ≤ 12} (by decide)
  have cells : Edits (c+M) B l u := by
    exact ⟨fun i => (congrFun fr.mem_eq _).trans (tab.data.row i),
      fun i => (congrFun fr.mem_eq _).trans (tab.data.col i),
      fun i => (congrFun fr.mem_eq _).trans (tab.data.weight i)⟩
  have dmax := (count_le a.edges k.succ).trans le
  change degree a.edges k.succ ≤ M at dmax
  obtain ⟨d,run,len,data,keep,mem⟩ := emitAll_spec col cells num (by omega)
    (by omega) (by omega) (by omega : piv (c+M) B < 2^w) (by omega)
  have hd := col.keep (by omega) (by omega) keep mem
  have hdM := (keep 19 (by decide)).trans ((fr.reg 19 (by decide)).trans size)
  have raw := raw_size a k
  obtain ⟨t,done,out,diag,f,rest⟩ := save_spec hd hdM (by rw [List.length_append]; omega) len
    ((keep 11 (by decide)).trans b) data fit
  refine ⟨_,(init.within.seq (run.seq done.within)).mono (by omega),
    ⟨?_,?_,?_,l ++ rawColumn a k,out,?_,?_⟩,?_,?_⟩
  · intro i
    by_cases e : i = k.succ
    · simpa [Store.step,e,Store.pivot_eq] using!
        (GraphAlgorithms.Schur.system_network (graph a.edges) _ h.nn).diag k.succ
    simpa [Store.step,e] using h.nn i
  · intro i hi
    obtain ⟨ne,inV⟩ := mem_erase.mp hi
    simpa [Store.step,ne] using h.zero i inV
  · intro i hi
    rw [diag]
    by_cases e : i = k
    · simp [e,Store.step]
    have old := h.pivot i (fun hv => hi (mem_erase.mpr ⟨by simpa using e,hv⟩))
    rw [mem _ (by unfold piv val src dst; omega),fr.mem_eq,old]
    simp [Store.step,e]
  · rw [List.length_append]
    exact Nat.add_le_add sz raw
  · simp only [Store.step,List.filterMap_append]
    funext x
    rw [show MatrixAlgorithms.SparseFactor.run (l ++ rawColumn a k) x =
      MatrixAlgorithms.SparseFactor.run (rawColumn a k) (MatrixAlgorithms.SparseFactor.run l x) by
        simp [MatrixAlgorithms.SparseFactor.run],same,raw_action a k h.nn]
    simp [MatrixAlgorithms.SparseFactor.run]
  · intro i hi
    have facts : ∀ i : Reg, Unchanged i → Saved i ∧ i ∉ {i : Reg | 4 ≤ i.val ∧ i.val ≤ 12} :=
      by decide
    exact (f i hi).trans ((keep i (facts i hi).1).trans (fr.reg i (facts i hi).2))
  intro i hi
  rw [rest i hi,mem _ (by unfold dst; omega),fr.mem_eq]

end
end GraphAlgorithms.Elim.Incidence.Machine
