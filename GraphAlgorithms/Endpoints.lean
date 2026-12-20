import GraphAlgorithms.Assembly
import GraphAlgorithms.SimpleGraph

/-! Transposed incidence and degree assembly use the same pair of reads.
A loop contributes twice to the degree and cancels in the signed product. -/
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m k w r q : ℕ} {G : Graph n m} {x : Vec k} {s : D}

def endpoint (addr src : Reg) : Block := .seq (loadAt 9 10 addr 3) (loadAt 8 10 src 3)

theorem endpoint_spec {addr src : Reg} {u : Fin n} {a : ℝ} (i : Fin m)
    (key : s.regs addr = .inl r) (value : s.regs src = .inl q) (live : Protected src)
    (idx : s.regs 3 = .inl i.val) (dest : s.mem (r+i.val) = .inl u.val)
    (cell : s.mem (q+i.val) = .inr a) (hr : r+m ≤ 2^w) (hq : q+m ≤ 2^w) (hn : n ≤ 2^w) :
    ∃ e, ExecWithin w (endpoint addr src) s e 4 ∧ e.regs 9 = .inl u.val ∧
      e.regs 8 = .inr a ∧ e.regs 3 = .inl i.val ∧ Keep s e ∧ e.mem = s.mem := by
  have first := exec_loadWordAt (dst := 9) (tmp := 10) key idx
    (by omega : r+i.val < 2^w) (by omega : u.val < 2^w) dest
  obtain ⟨_,_,hs9,hs10,_⟩ := protected_ne live
  have second := exec_loadFieldAt (s := (s.set 10 (.inl (r+i.val))).set 9 (.inl u.val))
    (dst := 8) (tmp := 10) (base := src) (index := 3) (a := q) (i := i.val)
    (by simp [Data.set,hs9,hs10,value]) (by exact idx) (by omega : q+i.val < 2^w) cell
  refine ⟨_,(first.seq second).within,rfl,rfl,idx,?_,rfl⟩
  intro j hj
  obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hj
  simp [Data.set,h8,h9,h10]

def negate (op : Block) : Block := .seq op (.op (.alu .neg 8 (fun _ => 8)))

theorem Contribution.neg {idx : Fin m → Fin n} {a : Vec m} {op : Block} {b : ℕ}
    (eval : Contribution G x idx a op b) : Contribution G x idx (-a) (negate op) (b+1) := by
  refine ⟨by simpa [negate,readOnly] using eval.1,?_⟩
  intro w r c v q p s t room i hi
  obtain ⟨e,run,key,value,counter,k,mem⟩ := eval.2 t room i hi
  have neg : Exec (M := real) w (.op (.alu .neg 8 (fun _ => 8))) e (e.set 8 (.inr (-a i))) 1 := by
    apply Cslib.Program.Exec.op
    change (Op.alu (M := real) .neg 8 (fun _ => 8)).eval w e = _
    simp [Op.eval, real, model, evalOp, admissible, value, Data.put]
  refine ⟨_,run.seq neg.within,key,rfl,counter,?_,mem⟩
  intro j hj
  exact (Function.update_of_ne (protected_ne hj).2.1 _ _).trans (k j hj)

theorem source_values (G : Graph n m) (x : Vec m) :
    Contribution G x G.src x (endpoint 7 12) 4 := by
  refine ⟨rfl,?_⟩
  intro w r c v q p s h fit i idx
  exact endpoint_spec i h.ptr.rows h.ptr.vec (by decide) idx (h.edges.row i) (h.data i)
    (h.left.trans h.fit.le) (h.vector.trans h.fit.le) (by omega)

theorem target_values (G : Graph n m) (x : Vec m) :
    Contribution G x G.dst x (endpoint 5 12) 4 := by
  refine ⟨rfl,?_⟩
  intro w r c v q p s h fit i idx
  exact endpoint_spec i h.ptr.cols h.ptr.vec (by decide) idx (h.edges.col i) (h.data i)
    (h.right.trans h.fit.le) (h.vector.trans h.fit.le) (by omega)

def transposeBody := both (endpoint 7 12) (negate (endpoint 5 12))

theorem transpose_spec (G : Graph n m) :
    Implements (.seq sparseSetup transposeBody) G.cells G.incidenceᵀ.mulVecLin
      (fun _ => 4*n+23*m+18) := by
  rw [show 4*n+23*m+18 = 4*n+m*(4+(4+1)+14)+10+8 by omega]
  apply implements G (by decide)
  intro w r c v q p s x tab cursor rows room
  rw [show G.incidenceᵀ.mulVecLin x = G.incidenceᵀ *ᵥ x by rfl,G.transpose_apply]
  exact both_spec (source_values G x) (target_values G x).neg tab cursor rows room

def transpose : Family Graph where
  cells := Graph.cells
  inj := fun h => Graph.cells_inj h
  action G := G.incidenceᵀ.mulVecLin
  cost {n m} _ _ := 4*n+23*m+18
  code := .seq sparseSetup transposeBody
  correct := transpose_spec

theorem transpose_work : UniformComputableInO (Application.enc transpose) vectorEnc
    (Application.result transpose) (fun a => a.m+a.n) (· + 1)
    (fun a w => Cslib.WordRAM.logWidth 8 (a.extent transpose) ≤ w) :=
  Application.work transpose (c := 29) (by decide) (by decide)
    (fun a => by change 4*a.m+23*a.n+18+11 ≤ 29*(a.m+a.n+1); omega)

theorem simple_spec (G : Graph n m) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (lists : G.adjacency = H.adjMatrix ℝ) :
    Implements laplacian.code G.cells (H.lapMatrix ℝ).mulVecLin (fun _ => 4*n+38*m+18) := by
  rw [← G.simple_lap H lists]
  exact lap_spec G

end
end GraphAlgorithms.Edges
