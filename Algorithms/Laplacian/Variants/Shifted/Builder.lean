import Algorithms.Laplacian.Variants.Shifted.Threshold
import Algorithms.Laplacian.Factor.Storage.Builder

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s t : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

open MatrixAlgorithms.SparseFactor
open Refinement (resultPtr thresholdAt packed)
variable {τ : ℝ}

theorem room_of_cap {F : Raw a.n a.n} (cap : F.ops.length ≤ (a.n+1)*((a.m+a.n)*r))
    (fit : (arena a r).high < 2^w) : thresholdAt (resultPtr a F) a.n < 2^w := by
  have eq := (arena a r).layout
  have off : (arena a r).tickets = cache a+1+1 := rfl
  rw [thresholdAt,resultPtr,Refinement.packed_length]
  omega

def targetBuilder : Block := .seq construct (.seq prepare sendWithTarget)

theorem targetBuilder_spec (pos : ∀ i, 0 < a.x i) (hr : 0 < r) (h : Source a r supply w s)
    (target : s.mem (cache a+1) = .inr τ) :
    let z := outcome a.G a.x pos hr supply
    ∃ t, ∃ F : Raw a.n a.n, ExecWithin w targetBuilder s t (budget a.n a.m r z+7) ∧
      Represents z F ∧ t.regs 0 = .inl 0 ∧ OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (packed a F) ∧
      t.mem (thresholdAt (resultPtr a F) a.n) = .inr τ ∧
      thresholdAt (resultPtr a F) a.n < 2^w := by
  obtain ⟨d,run,head,out,cap,data⟩ :=
    construct_spec pos hr h.zero h.data h.count h.tape h.wide h.fit
  obtain ⟨u,F,init,ok,ready,mat,diag,mem⟩ := ready_to_send (p := cache a) head rfl out cap h.fit
  have eq := (arena a r).layout
  have off : (arena a r).tickets = cache a+1+1 := rfl
  have fit := h.fit
  have room := room_of_cap (F := F) (ok.length.trans cap) fit
  have saved : u.mem (cache a+1) = .inr τ :=
    (congrFun mem _).trans ((data _ (by omega)).trans target)
  obtain ⟨t,sendRun,stored,zero,rest,cell⟩ :=
    sendWithTarget_spec ready mat diag (ok.length.trans cap) (by omega) (by omega) saved room
  refine ⟨_,F,(run.seq (init.seq sendRun).within).mono ?_,ok,zero,keepSlice h.data ?_,
    stored,cell,room⟩
  · have sz := ok.length
    unfold budget
    omega
  intro i hi
  rw [Refinement.size] at hi
  exact (rest _ (by omega)).trans ((congrFun mem _).trans (data _ (by omega)))

end
end GraphAlgorithms.Elim.Incidence.Machine
