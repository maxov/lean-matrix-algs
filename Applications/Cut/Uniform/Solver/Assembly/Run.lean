import Applications.Cut.Uniform.Solver.Assembly.Data
import Applications.Cut.Uniform.Solver.Assembly.Edges
import Algorithms.Graph.Incidence.DegreeAt

/-! Assemble the capacities for the sweep, the rate-system weights,
and the degree vector from the price slice and incumbent score. The
three arrays start after the price vector and do not overlap it. -/
noncomputable section
namespace UniformCut.RAM.Assembly
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic GraphAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m q k w p r c v u : ℕ} {s : D} {T : Type}
    {b : Numerical.Board n m (Fin q) (Fin k)}
    {state : PricedState.State n m (Fin q) T}

def halfArgs (n p : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word n))) <|
  .seq (.op (.const 4 (.word p))) (.op (.const 7 (.rational (1/2))))

def degree (n m r c p : ℕ) : Block :=
  .seq (Edges.degreeAt n m r c p) <| .seq (halfArgs n p) Kernel.scale

theorem degree_spec {G : GraphAlgorithms.Graph n m}
    (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (base : s.regs 16 = .inl v) (data : Holds s v G.weight)
    (hr : r+m ≤ p) (hc : c+m ≤ p) (hv : v+m ≤ p) (one : 1 < 2^w)
    (room : p+n < 2^w) :
    ∃ t, ExecWithin w (degree n m r c p) s t (12*n+22*m+26) ∧
      Holds t p ((1/2:ℝ) • G.degree) ∧ Outside s t p n := by
  obtain ⟨d,go,raw,fr⟩ := Edges.degreeAt_spec rows cols base data hr hc hv one room
  have init : ∃ e, Exec w (halfArgs n p) d e 4 ∧ Bounds e n ∧ e.regs 4 = .inl p ∧
      e.regs 7 = .inr (1/2:ℝ) ∧ e.mem = d.mem := by
    refine ⟨_,thenDo 3 (exec_word one) <| thenDo 2 (exec_word (by omega : n < 2^w)) <|
      thenDo 1 (exec_word (by omega : p < 2^w)) (exec_rational w (1/2)),
      ⟨rfl,rfl⟩,rfl,?_,rfl⟩
    norm_num [Data.set]
  obtain ⟨e,args,h,ptr,val,mem⟩ := init
  obtain ⟨t,run,_,out,_,keep⟩ := scale_spec (x := G.degree) h ptr val
    (by omega : n < 2^w) room.le (fun i => (congrFun mem _).trans (raw i))
  exact ⟨_,(go.seq (args.within.seq run.within)).mono (by omega),out,
    fun j hj => (keep j hj).trans ((congrFun mem j).trans (fr j hj))⟩

def assemble (n m r c u p : ℕ) : Block :=
  .seq (scales n) <| .seq (edgeArrays m u p) (degree n m r c (p+m+m))

def time (n m : ℕ) := 253+15*Work.bits n+45*m+12*n

structure Output (b : Numerical.Board n m (Fin q) (Fin k))
    (state : PricedState.State n m (Fin q) T) (p : ℕ) (s : D) : Prop where
  scaled : Holds s p (PricedState.scaled b.G b.t state)
  weights : Holds s (p+m) (PricedState.weights b.G b.is b.ls b.owner b.t state)
  degree : Holds s (p+m+m) (PricedState.degree b.G b.is b.ls b.owner b.t state)

theorem assemble_spec (rows : Indices s r b.G.src) (cols : Indices s c b.G.dst)
    (clip : Holds s u (Numerical.clipped b))
    (ptr : s.regs 3 = .inl v) (prices : Holds s (v+1) (b.prices state))
    (score : s.regs 19 = .inr (Sides.value (List.finRange n) (List.finRange m)
      (Numerical.clipped b) b.G.src b.G.dst state.X))
    (hr : r+m ≤ p) (hc : c+m ≤ p) (hv : v+1+m ≤ p) (hu : u+m ≤ p)
    (room : p+m+m+n < 2^w) :
    ∃ t, ExecWithin w (assemble n m r c u p) s t (time n m) ∧
      Output b state p t ∧ Outside s t p (m+m+n) := by
  have hn := b.hn
  obtain ⟨d,init,mul,inv,addr,mem⟩ := scales_spec hn
    (by omega : n < 2^w) ptr (by omega) score
  obtain ⟨e,edge,scaled,weights,keep⟩ := edgeArrays_spec (lam := b.prices state)
    (u := Numerical.clipped b) mul inv addr (fun i => (congrFun mem _).trans (clip i))
    (fun i => (congrFun mem _).trans (prices i)) hu hv (by omega : 1 < 2^w) (by omega)
  have low (j) (hj : j < p) : e.mem j = s.mem j :=
    (keep j (.inl hj)).trans (congrFun mem j)
  obtain ⟨t,deg,out,rest⟩ := degree_spec (G := b.priceGraph state)
    (r := r) (c := c) (s := e) (fun i => (low _ (by omega)).trans (rows i))
    (fun i => (low _ (by omega)).trans (cols i))
    ((Frame.saved edge.within 16 (by rfl)).trans addr)
    (fun i => (low _ (by omega)).trans (prices i))
    (by omega) (by omega) (by omega) (by omega) room
  rw [b.half_degree] at out
  refine ⟨_,(init.seq (edge.within.seq deg)).mono (by unfold time; omega),
    ⟨fun i => (rest _ (by omega)).trans (scaled i),
      fun i => (rest _ (by omega)).trans (weights i),out⟩,?_⟩
  intro j hj
  rw [rest _ (by omega),keep _ (by omega),mem]

end UniformCut.RAM.Assembly
