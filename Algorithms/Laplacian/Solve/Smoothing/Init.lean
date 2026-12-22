import Algorithms.Laplacian.Solve.Solver.Iteration
import Algorithms.Laplacian.Solve.Smoothing.Rate

/-! Compile the initialization, including the degree computation, reciprocal
and zero fill. Scratch has arbitrary contents on entry. -/
namespace GraphAlgorithms.Smoothing
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open GraphAlgorithms.Iteration
noncomputable section
variable (z : Input) {w : ℕ} {s : D}

structure Inv (start : D) (w i : ℕ) (s : D) : Prop extends Fixed z w s where
  rate : s.regs 15 = .inr (bound z.G)⁻¹
  idx : s.regs 17 = .inl i
  current : Holds s (dest z) (iterate z.G z.x (bound z.G) i)
  rest : Outside start s (dest z) (2*z.n)

def init : Block := .seq setup <| .seq Edges.degreeBody (.seq chooseRate clear)

theorem init_spec (zero : s.regs 0 = .inl 0) (stored : OutputsSlice s.mem 0 (enc.encode z))
    (room : image z+z.n < 2^w) (fits : z.k < 2^w) :
    ∃ t, ExecWithin w init s t (15*z.n+22*z.m+45) ∧ Inv z s w 0 t := by
  obtain ⟨d,run,h,idx,tab,cursor,mem⟩ := setup_spec z zero stored room fits
  obtain ⟨e,deg,_,data,rest⟩ := Edges.degree_spec tab cursor h.rows room
  have k := preserves deg (show saves Edges.degreeBody from by decide)
  obtain ⟨f,pick,rate,keep,same⟩ := choose_spec z.G (h.toHeader.keep k)
    ((k 20 (by decide)).trans h.img) room data
  have off := offsets z
  have hf : Fixed z w f := h.keep (fun i hi ne _ => (keep i hi ne).trans (k i hi))
    (fun i hi => (congrFun same _).trans (rest i (by omega)))
  obtain ⟨t,fill,live,zeros,frame⟩ := clear_spec z hf
  refine ⟨_,(run.within.seq (deg.seq (pick.seq fill))).mono (by omega),
    hf.keep (fun i hi _ _ => live i hi) (fun i hi => frame i (by omega)),
    (live 15 (by decide)).trans rate,(live 17 (by decide)).trans
      ((keep 17 (by decide) (by decide)).trans ((k 17 (by decide)).trans idx)),zeros,?_⟩
  intro i hi
  exact (frame i (by omega)).trans ((congrFun same _).trans
    ((rest i (by omega)).trans (congrFun mem _)))

end
end GraphAlgorithms.Smoothing
