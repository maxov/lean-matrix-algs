import Algorithms.Laplacian.Factor.Storage.Step.Choose

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {M w n q : ℕ} {s t : D} {x : Arena (n+1) M} {a : Store (n+1)} {k : Fin (n+1)}
  {V dead : Finset (Fin (n+1))} {H : Bag (n+1)} {supply : Supply (n+1) M}
  {v : Fin q → Fin (n+1)}

abbrev Ready (x : Arena (n+1) M) (k : Fin (n+1)) (s : D) :=
  Reader (n+1) ((n+1)*M) x.rows x.flags x.ends x.wt k s

def projectRow : Block := .seq readRow output

theorem projectRow_spec (h : Ready x k s) (size : s.regs 19 = .inl M)
    (rows : Rows ((n+1)*M) x.rows H s) (flags : Marked dead x.flags s)
    (pack : Packed V a x.factor ((n+1)*M) s) (edge : live dead H = a.edges)
    (hk : k ∈ V) (fresh : k ∉ dead) (away : k ≠ 0)
    (hist : H.length ≤ (n+1)*M) (cap : a.draws+M ≤ (n+1)*M)
    (le : a.edges.length ≤ M) (fit : x.high < 2^w) (z : Tape (degree a.edges k)) :
    ∃ t, ExecWithin w projectRow s t (7+19*degree H k+(16+17*degree a.edges k)) ∧
      Ready x k t ∧ t.regs 19 = .inl M ∧ t.regs 14 = s.regs 14 ∧
      t.regs 2 = .inl (degree a.edges k) ∧ Indices t x.ends (endpoint a.edges k) ∧ Holds t x.wt (weights a.edges k) ∧
      Packed (V.erase k) (a.step k z) x.factor ((n+1)*M) t ∧
      (∀ i, i < x.ends → t.mem i = s.mem i) := by
  cases k using Fin.cases with
  | zero => contradiction
  | succ j =>
    have eq := x.layout
    have bound := fits j.succ le
    obtain ⟨d,scan,buf,keep,mem⟩ := readRow_spec h rows flags fresh hist le_rfl
      (by omega) (by rw [edge]; omega) (by rw [edge]; omega : x.wt+degree (live dead H) j.succ < 2^w)
    rw [edge] at buf mem
    have hd := h.keep keep
    have sz := (keep 19 (by decide)).trans size
    have pd := pack.keep (t := d) (by omega) (fun i lo _ => mem i (.inr (by omega)))
    have room : x.scratch < 2^w := by omega
    obtain ⟨t,emit,out,f,rest⟩ := output_spec hd.zero hd.one hd.dim sz hd.lab hd.weight hd.pivot
      buf hk pd (by omega) le_rfl le rfl room z
    have after : Ready x j.succ t :=
      ⟨⟨(f 1 (by decide)).trans hd.one,(f 20 (by decide)).trans hd.lengths,
        (f 21 (by decide)).trans hd.labels,(f 22 (by decide)).trans hd.weights,
        (f 23 (by decide)).trans hd.dim⟩,(f 0 (by decide)).trans hd.zero,
        (f 16 (by decide)).trans hd.lab,(f 15 (by decide)).trans hd.weight,
        (f 17 (by decide)).trans hd.mark,(f 18 (by decide)).trans hd.pivot⟩
    have low : x.ends ≤ x.wt := Nat.le_add_right _ _
    have old (i) (hi : i < x.factor) : t.mem i = d.mem i := rest _ (.inl hi)
    refine ⟨_,scan.seq emit,after,(f 19 (by decide)).trans sz,
      (f 14 (by decide)).trans (keep 14 (by decide)),
      (f 2 (by decide)).trans buf.len,fun i => (old _ (by omega)).trans (buf.ends i),
      fun i => (old _ (by omega)).trans (buf.weights i),out,
      fun i hi => (old i (by omega)).trans (mem i (.inl hi))⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
