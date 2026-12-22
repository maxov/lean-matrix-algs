import Algorithms.Laplacian.Factor.Storage.Output.Finish
import Algorithms.Laplacian.Elimination.Theory.Incidence.Law

/-! End-to-end factor construction on one tagged memory. This interface
includes the final conversion into the exact layout read by Refinement.query. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s t : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

open MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur

def builder : Block := .seq construct finish

def budget (n m r : ℕ) (z : Store (n+1)) :=
  pathTime n m r z + (21*z.draws+7*n+53)

structure Source (a : Problem) (r : ℕ) (supply : Supply (a.n+1) ((a.m+a.n)*r))
    (w : ℕ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  data : OutputsSlice s.mem 0 (Refinement.enc.encode a)
  count : s.mem (cache a) = .inl r
  tape : Loaded (arena a r) supply s
  wide : r < 2^w
  fit : (arena a r).high < 2^w

theorem builder_nonneg_spec (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r) (h : Source a r supply w s) :
    let z := outcomeNonneg a.G a.x nn hr supply
    ∃ t, ∃ F : Raw a.n a.n, ExecWithin w builder s t (budget a.n a.m r z) ∧
      Represents z F ∧ F.ops.length ≤ (a.n+1)*((a.m+a.n)*r) ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (Refinement.packed a F) ∧
      t.regs 7 = .inl (cache a) ∧ t.regs 0 = .inl 0 := by
  obtain ⟨d,run,head,out,cap,data⟩ :=
    construct_nonneg_spec nn hr h.zero h.data h.count h.tape h.wide h.fit
  obtain ⟨t,F,pack,ok,stored,ret,zero,rest⟩ :=
    finish_spec (p := cache a) head rfl out cap h.fit
  refine ⟨_,F,run.seq pack,ok,ok.length.trans cap,keepSlice h.data ?_,stored,ret,zero⟩
  intro i hi
  rw [Refinement.size] at hi
  have eq := (arena a r).layout
  have off : (arena a r).tickets = cache a+1+1 := rfl
  exact (rest _ (by omega)).trans (data _ (by omega))

theorem builder_spec (pos : ∀ i, 0 < a.x i) (hr : 0 < r) (h : Source a r supply w s) :
    let z := outcome a.G a.x pos hr supply
    ∃ t, ∃ F : Raw a.n a.n, ExecWithin w builder s t (budget a.n a.m r z) ∧
      Represents z F ∧ F.ops.length ≤ (a.n+1)*((a.m+a.n)*r) ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (Refinement.packed a F) ∧
      t.regs 7 = .inl (cache a) ∧ t.regs 0 = .inl 0 :=
  builder_nonneg_spec (fun i => (pos i).le) hr h

theorem Represents.good {z : Store (n+1)} {f : Raw n n} {F : Factor n} {A : Mat n}
    (h : Represents z f) (ops : F.ops = z.ops.filterMap project)
    (piv : ∀ i, F.pivot i = 2*z.diag i.succ) (g : Good F A) :
    ∃ L : Factor n, L.raw = f ∧ Good L A ∧ L.ops.length ≤ z.draws := by
  have eq := h.action
  rw [← ops] at eq
  have same : f.pivot = F.pivot := funext fun i => (h.pivot i).trans (piv i).symm
  refine ⟨⟨f.ops,f.pivot,by rw [same]; exact F.pos⟩,rfl,?_,h.length⟩
  intro x
  simpa only [transpose_action eq,same] using g x

end
end GraphAlgorithms.Elim.Incidence.Machine
