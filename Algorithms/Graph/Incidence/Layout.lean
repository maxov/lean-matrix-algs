import Algorithms.Graph.Basic.Theory
import Algorithms.Matrix.Operator.Family

/-! Graph operators read three length-prefixed arrays in their supplied
order. A coordinate records one oriented edge, including loops, parallel
edges and zero weights. No incidence or Laplacian matrix is materialized. -/
namespace GraphAlgorithms
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m k l w r c v q p : ℕ} {G : Graph n m} {x : Vec k} {s t : D}

def Graph.coords (G : Graph n m) : COO n n m := ⟨G.src,G.dst,G.weight⟩
def Graph.cells (G : Graph n m) := COO.triplesEnc.encode G.coords.triples

theorem Graph.cells_inj : Function.Injective (@Graph.cells n m) := by
  rintro ⟨s,t,a,h⟩ ⟨u,v,b,g⟩ eq
  have same := COO.triples_injective (COO.triplesEnc.injective eq)
  simp only [coords,COO.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  rfl

theorem Graph.cells_length (G : Graph n m) : G.cells.length = 3*m+3 := by
  rw [cells,COO.triples_length]
  unfold COO.height COO.weights COO.columns
  omega

namespace Edges

structure Table (G : Graph n m) (x : Vec k) (w r c v q p : ℕ) (s : D) : Prop where
  ptr : COO.Pointers s m r c v q p
  edges : COO.Arrays s r c v G.coords
  data : Holds s q x
  left : r+m ≤ p
  right : c+m ≤ p
  weight : v+m ≤ p
  vector : q+k ≤ p
  fit : p < 2^w

theorem Table.keep {a : ℕ} (h : Table G x w r c v q p s)
    (regs : Keep s t) (mem : Outside s t p a) : Table G x w r c v q p t :=
  ⟨h.ptr.keep regs,h.edges.keep mem h.left h.right h.weight,
    fun i => (mem _ (by have := h.vector; omega)).trans (h.data i),
    h.left,h.right,h.weight,h.vector,h.fit⟩

theorem Table.before (h : Table G x w r c v q p s)
    (regs : ∀ j ∉ ({3,8,9,10,11,13} : Set Reg), t.regs j = s.regs j)
    (mem : ∀ i < p, t.mem i = s.mem i) : Table G x w r c v q p t := by
  exact ⟨⟨⟨(regs 1 (by decide)).trans h.ptr.one,(regs 2 (by decide)).trans h.ptr.len⟩,
    (regs 7 (by decide)).trans h.ptr.rows,(regs 5 (by decide)).trans h.ptr.cols,
    (regs 6 (by decide)).trans h.ptr.weights,(regs 12 (by decide)).trans h.ptr.vec,
    (regs 4 (by decide)).trans h.ptr.dest⟩,
    ⟨fun i => (mem _ (by have := h.left; omega)).trans (h.edges.row i),
     fun i => (mem _ (by have := h.right; omega)).trans (h.edges.col i),
     fun i => (mem _ (by have := h.weight; omega)).trans (h.edges.weight i)⟩,
    fun i => (mem _ (by have := h.vector; omega)).trans (h.data i),
    h.left,h.right,h.weight,h.vector,h.fit⟩

theorem setup {u : ℕ} (h : Args s l k u q p) (sp : Space w l k u q p G.cells)
    (cells : OutputsSlice s.mem u G.cells) (vec : Holds s q x) :
    ∃ d, Exec w sparseSetup s d 8 ∧
      Table G x w (u+1) (u+COO.columns m) (u+COO.weights m) q p d ∧
      d.regs 13 = .inl p ∧ d.regs 14 = .inl l ∧ d.mem = s.mem := by
  obtain ⟨ha,hx,room⟩ := sp
  rw [Graph.cells,COO.triples_length] at ha
  obtain ⟨len,mat⟩ := COO.unpack_arrays (A := G.coords) cells
  obtain ⟨d,beginRun,ptr,cur,nr,mem⟩ := sparseSetup_spec h len ha (by omega) room
  unfold COO.height COO.weights COO.columns at ha
  have hr : u+1+m ≤ p := by omega
  have hc : u+COO.columns m+m ≤ p := by unfold COO.columns; omega
  have hv : u+COO.weights m+m ≤ p := by unfold COO.weights COO.columns; omega
  have table : Table G x w (u+1) (u+COO.columns m) (u+COO.weights m) q p d :=
    ⟨ptr,mat.keep (len := l) (fun i _ => congrFun mem i) hr hc hv,
     fun i => (congrFun mem _).trans (vec i),hr,hc,hv,hx,by omega⟩
  exact ⟨d,beginRun,table,cur,nr,mem⟩

/-- Load the pointers once, then run an operator body on the live slices. -/
theorem implements (G : Graph n m) {a : Vec k →ₗ[ℝ] Vec l} {body : Block} {b : ℕ}
    (live : saves (.seq sparseSetup body))
    (compute : ∀ {w r c v q p : ℕ} {s : D} {x : Vec k}, Table G x w r c v q p s →
      s.regs 13 = .inl p → s.regs 14 = .inl l → p+l < 2^w →
      ∃ t, ExecWithin w body s t b ∧ Writes w body s p l ∧
        Holds t p (a x) ∧ Outside s t p l) :
    Implements (.seq sparseSetup body) G.cells a (fun _ => b+8) := by
  intro w u q p s x h sp cells vec
  obtain ⟨d,beginRun,table,cur,nr,mem⟩ := setup (G := G) h sp cells vec
  obtain ⟨t,run,confined,out,frame⟩ := compute table cur nr sp.room
  have exec := beginRun.within.seq run
  exact ⟨_,exec.mono (by dsimp; omega),AtOps.seq beginRun.within (WritesIn.read rfl) confined,
    out,preserves exec live,fun i hi => (frame i hi).trans (congrFun mem i)⟩

end Edges
end
end GraphAlgorithms
