import GraphAlgorithms.SmoothingInput

/-! Compile the initialization, including the degree computation, reciprocal
and zero fill. Scratch has arbitrary contents on entry. -/
namespace GraphAlgorithms.Smoothing
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable (z : Input) {w : ℕ} {s : D}

structure Inv (start : D) (w i : ℕ) (s : D) : Prop extends Fixed z w s where
  rate : s.regs 15 = .inr (bound z.G)⁻¹
  idx : s.regs 17 = .inl i
  current : Holds s (dest z) (iterate z.G z.x (bound z.G) i)
  rest : Outside start s (dest z) (2*z.n)

def clear : Block :=
  .seq (.op (.copy 13 19)) <| .seq (.op (.const 8 (.rational 0))) (alloc 13 14 11 1 8)

theorem clear_spec (h : Fixed z w s) :
    ∃ t, ExecWithin w clear s t (4*z.n+5) ∧ Preserves s t ∧
      Holds t (dest z) (0 : Vec z.n) ∧ Outside s t (dest z) z.n := by
  have room := h.room
  have off := offsets z
  have a := exec_copy (dst := 13) h.vec (by omega : dest z < 2^w)
  let d := s.set 13 (.inl (dest z))
  have b := exec_zero (s := d) (dst := 8) (w := w)
  let e := d.set 8 (.inr 0)
  obtain ⟨t,run,_,_,_,filled,frame⟩ := alloc_spec (s := e) (ptr := 13) (len := 14)
    (limit := 11) (one := 1) (value := 8) (v := .inr 0) (base := dest z) (n := z.n)
    rfl h.rows h.one rfl (by omega : dest z+z.n < 2^w) rfl (by decide) (by decide) (by decide)
  have all : ExecWithin w clear s t (4*z.n+5) := (a.within.seq (b.within.seq run.within)).mono (by omega)
  exact ⟨_,all,preserves all (by decide),fun i => filled i i.isLt,
    fun i hi => frame.mem i (by simp; omega)⟩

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
