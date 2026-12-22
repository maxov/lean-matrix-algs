import Algorithms.Laplacian.Solve.Solver.Basic

/-! Compute b − Lx in place over the Laplacian image, call the
prepared service only on this range vector, then add the correction. -/
namespace GraphAlgorithms.Solver
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator GraphAlgorithms.Iteration
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable (z : Input) {w i : ℕ} {s start : D}

def residual : Block :=
  .seq (invoke Edges.laplacian.code 14 0 19 20) <| .seq (point 14 18 20) subFrom

theorem residual_spec (h : Buffers z w s) {x : Vec z.n} (cur : Holds s (dest z) x) :
    ∃ t, ExecWithin w residual s t (14*z.n+38*z.m+28) ∧
      Holds t (image z) (z.x - z.G.lap *ᵥ x) ∧ Preserves s t ∧ Outside s t (image z) z.n := by
  have off := offsets z
  have room := h.room
  have sp : Space w z.n z.n 0 (dest z) (image z) z.G.cells := ⟨by omega,by omega,room⟩
  obtain ⟨d,lap,_,out,k,rest⟩ := Implements.invoke_spec (Edges.lap_spec z.G) h.toHeader
    h.rows h.zero h.vec h.img (by decide) (by decide) (by decide) sp h.data cur
  have hd := h.keep k (fun j hj => rest j (by omega))
  obtain ⟨e,move,head,r,l,_,mem⟩ := point_spec hd.toHeader hd.rows hd.rhs hd.img
    (by decide) (by decide) (by omega : z.n < 2^w) (by omega) (by omega)
  obtain ⟨t,sub,_,ans,_,frame⟩ := subFrom_spec (x := z.G.lap *ᵥ x) (y := z.x)
    head l r (by omega : z.n < 2^w) room.le (by omega) (by omega)
    (fun j => (congrFun mem _).trans (out j)) (fun j => (congrFun mem _).trans (hd.input j))
  have all : ExecWithin w residual s t (14*z.n+38*z.m+28) :=
    (lap.seq (move.seq sub).within).mono (by omega)
  exact ⟨_,all,ans,preserves all (by decide),
    fun j hj => (frame _ hj).trans ((congrFun mem _).trans (rest _ hj))⟩

def updateX : Block := .seq (point 14 22 19) Kernel.add

theorem updateX_spec (h : Buffers z w s) {x y : Vec z.n} (cur : Holds s (dest z) x)
    (corr : Holds s (correction z) y) :
    ∃ t, ExecWithin w updateX s t (10*z.n+6) ∧ Holds t (dest z) (x+y) ∧
      Preserves s t ∧ Outside s t (dest z) z.n := by
  have off := offsets z
  have ec : correction z = image z+z.n := rfl
  have room : correction z+z.n < 2^w := h.space
  obtain ⟨d,move,head,r,l,_,mem⟩ := point_spec h.toHeader h.rows h.ans h.vec
    (by decide) (by decide) (by omega : z.n < 2^w) (by omega) (by omega)
  obtain ⟨t,add,_,out,_,frame⟩ := Kernel.add_spec (x := x) (y := y)
    head l r (by omega : z.n < 2^w) (by omega) room.le (by omega)
    (fun j => (congrFun mem _).trans (cur j)) (fun j => (congrFun mem _).trans (corr j))
  have all : ExecWithin w updateX s t (10*z.n+6) := (move.seq add).within.mono (by omega)
  exact ⟨_,all,out,preserves all (by decide),fun j hj => (frame _ hj).trans (congrFun mem _)⟩

variable (S : Solver)

def body : Block :=
  .seq residual <| .seq S.query <| .seq updateX (.op (.alu .wordAdd 17 ![17,1]))

def stepTime := S.queryTime z.G+24*z.n+38*z.m+35

theorem body_spec (ok : S.supports z.G) (v : Vec z.n) (sol : z.G.lap *ᵥ v = z.x)
    (h : S.Inv z start w i s) (hi : i < z.k) :
    ∃ t, ExecWithin w S.body s t (S.stepTime z) ∧ S.Inv z start w (i+1) t := by
  let x := S.approx z.G z.x i
  have off := offsets z
  have ec : correction z = image z+z.n := rfl
  obtain ⟨d,run,res,k,frame⟩ := residual_spec z h.toBuffers h.current
  have range : Holds d (image z) (z.G.lap *ᵥ (v-x)) := by rw [Matrix.mulVec_sub,sol]; exact res
  have hd := h.toBuffers.keep k (fun j hj => frame j (by omega))
  have ready := S.stable h.ready (t := d) (fun j hj => frame _ (by omega))
  have cur : Holds d (dest z) x := fun j => (frame _ (by omega)).trans (h.current j)
  obtain ⟨e,query,keep,rest,next,corr⟩ := S.call ok hd h.enough ready x (v-x) cur range
  have he := hd.keep keep (fun j hj => rest j (by omega))
  rw [Matrix.mulVec_sub,sol] at corr
  obtain ⟨f,add,out,live,last⟩ := updateX_spec z he (x := x)
    (fun j => (rest _ (by omega)).trans (cur j)) corr
  have saved := (k.trans keep).trans live
  have inc := exec_wordAdd (dst := 17) ((saved 17 (by decide)).trans h.idx)
    ((saved 1 (by decide)).trans h.one) ((Nat.succ_le_of_lt hi).trans_lt h.fits)
  refine ⟨_,(run.seq (query.seq (add.seq inc.within))).mono (by unfold stepTime; omega),
    ⟨h.toFixed.keep (fun j hj _ ne => (Function.update_of_ne ne _ _).trans (saved j hj))
      (fun j hj => (last _ (by omega)).trans ((rest _ (by omega)).trans (frame _ (by omega)))),
      (saved 22 (by decide)).trans h.ans,h.space⟩,
    h.enough,rfl,S.stable next (fun j hj => last _ (by omega)),fun j => out j,?_⟩
  intro j hj
  exact (last _ (by omega)).trans ((rest _ (by omega)).trans
    ((frame _ (by omega)).trans (h.rest _ hj)))

end
end GraphAlgorithms.Solver
