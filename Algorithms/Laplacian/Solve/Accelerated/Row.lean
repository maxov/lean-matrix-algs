import Algorithms.Solvers.Chebyshev.Prepared
import Algorithms.Solvers.Factorization.Operator
import Algorithms.Graph.Incidence.Laplacian
import Algorithms.Laplacian.Solve.Theory.Accelerated
import Algorithms.Laplacian.Factor.Storage.Output.Finish

/-! One sparse-factor Chebyshev solve on a live row. The right-hand side
is replaced with its solution. The next row uses the same operator pointers,
iteration count and four scratch vectors. -/
noncomputable section
namespace GraphAlgorithms.Elim.Accelerated
open MatrixAlgorithms MatrixAlgorithms.SparseFactor MatrixAlgorithms.Chebyshev.RAM
open Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w k q p u : ℕ} {G : Graph n m} {F : Raw n n} {b : Vec n}

def applyFactor (G : Graph n m) (F : Raw n n) (k : ℕ) (b : Vec n) :=
  Chebyshev.solve G.lap.mulVecLin (action F.ops F.pivot) b 0 (1/3:ℝ) 1 k

theorem applyFactor_eq {z : Store (n+1)} (h : Incidence.Machine.Represents z F)
    (G : Graph n m) (p : ℕ) (b : Vec n) :
    applyFactor G F (iterations p) b = query G z p b := by
  rw [applyFactor,query,action_congr h.action (funext h.pivot)]

structure Pointers (n k q p u : ℕ) (s : D) : Prop extends Operator.Header s n where
  count : s.regs 16 = .inl k
  graph : s.regs 18 = .inl 0
  factor : s.regs 19 = .inl q
  rhs : s.regs 20 = .inl p
  free : s.regs 21 = .inl u

private def putBack : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 4 20)) <| .seq (Kernel.copy 21) <|
  .seq (.op (.alu .wordSub 21 ![21,1])) (.op (.alu .wordAdd 20 ![20,14]))

private theorem putBack_spec {s : D} (h : Pointers n k q p (u+1) s)
    (values : Holds s (u+1) b) (sep : p+n ≤ u) (room : u+1+n < 2^w) :
    ∃ t, ExecWithin w putBack s t (7*n+7) ∧ Pointers n k q (p+n) u t ∧
      Holds t p b ∧ Outside s t p n := by
  have size := exec_copy (s := s) (dst := 2) h.rows (by omega : n < 2^w)
  have target := exec_copy (s := s.set 2 (.inl n)) (dst := 4) (a := 20) (n := p)
    h.rhs (by omega : p < 2^w)
  let d := (s.set 2 (.inl n)).set 4 (.inl p)
  obtain ⟨e,copy,_,out,keep,frame⟩ := Kernel.copy_spec (s := d) (src := 21)
    (z := fun j => .inr (b j)) (p := p) (q := u+1) ⟨h.one,rfl⟩ rfl h.free (by decide)
    (by omega : n < 2^w) (by omega) room.le (.inr (by omega)) values (fun _ => rfl)
  have one := (keep 1 (by decide)).trans h.one
  have base := exec_wordSub (dst := 21) ((keep 21 (by decide)).trans h.free) one
    (by omega : u+1 < 2^w) (by omega)
  have next := exec_wordAdd (x := e.set 21 (.inl u)) (dst := 20) (a := 20) (b := 14)
    (u := p) (v := n) ((keep 20 (by decide)).trans h.rhs)
    ((keep 14 (by decide)).trans h.rows) (by omega : p+n < 2^w)
  exact ⟨_,(size.seq (target.seq (copy.seq (base.seq next)))).within.mono (by omega),
    ⟨⟨(keep 0 (by decide)).trans h.zero,one,(keep 14 (by decide)).trans h.rows⟩,
      (keep 16 (by decide)).trans h.count,(keep 18 (by decide)).trans h.graph,
      (keep 19 (by decide)).trans h.factor,rfl,rfl⟩,out,frame⟩

def solveRow : Code real 29 :=
  .seq (Chebyshev.RAM.fromZero Edges.laplacian family) (Chebyshev.RAM.lift putBack)

def passCost (n m z : ℕ) := 56*n+38*m+34*z+92

def rowCost (n m z k : ℕ) := 15*n+32+k*passCost n m z

/-- No spectral or load-balancing assumption on the factor is required.
The bound uses the actual number of stored edits. -/
theorem solveRow_spec {s : Machine} (h : Pointers n k q p u (view s))
    (graph : OutputsSlice s.mem 0 G.cells) (factor : OutputsSlice s.mem q (cells F.ops F.pivot))
    (rhs : Holds (view s) p b) (mat : G.cells.length ≤ u) (aux : q+(cells F.ops F.pivot).length ≤ u)
    (sep : p+n ≤ u) (room : u+1+4*n < 2^w) (fit : k < 2^w) :
    ∃ t, ExecWithin w solveRow s t (rowCost n m F.ops.length k) ∧
      Pointers n k q (p+n) u (view t) ∧ Holds (view t) p (applyFactor G F k b) ∧
      ∀ j, (j < p ∨ p+n ≤ j) → (j < u ∨ u+(1+4*n) ≤ j) → t.mem j = s.mem j := by
  let z : Chebyshev.RAM.Input Edges.Network Raw :=
    ⟨n,⟨rfl,m,G⟩,F,0,b,1/3,1,k⟩
  have ready : Preconditioned.Prepared Edges.laplacian family z.problem w 0 q p u (view s) :=
    ⟨h.toHeader,h.count,h.graph,h.factor,h.rhs,h.free,rhs,graph,factor,
      by change 0+G.cells.length ≤ u; omega,aux,sep,
      by change u+1+n+n+n < 2^w; omega,fit⟩
  let T := 4*n+38*m+18+(34*F.ops.length+20*n+30)
  obtain ⟨d,run,fixed,result,rest⟩ := fromZero_spec Edges.laplacian family z ready
    rfl rfl rfl room (T := T) (fun _ _ => le_rfl)
  have next : Pointers n k q p (u+1) (view d) :=
    ⟨fixed.toHeader,fixed.count,fixed.mat,fixed.precond,fixed.rhs,fixed.cur⟩
  obtain ⟨e,copy,endPtr,out,frame⟩ := putBack_spec next result sep
    (by omega : u+1+n < 2^w)
  obtain ⟨t,finish,eq,_⟩ := Registers.invokeWithin (by decide : 24 ≤ 29) copy
  change view t = e at eq
  subst e
  refine ⟨_,(run.seq finish).mono ?_,endPtr,out,fun j a b => (frame j a).trans (rest j b)⟩
  change fromZeroCost n k T + (7*n+7) ≤ _
  unfold rowCost passCost fromZeroCost T
  exact le_of_eq (by ring)

end GraphAlgorithms.Elim.Accelerated
