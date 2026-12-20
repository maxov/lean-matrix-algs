import GraphAlgorithms.Incidence

/-! Clear the destination once and scatter contributions to both ends.
The two terms may have different prices. -/
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m k w r c v q p b : ℕ} {G : Graph n m} {x : Vec k} {s : D}

def Contribution (G : Graph n m) (x : Vec k) (idx : Fin m → Fin n) (value : Vec m)
    (op : Block) (b : ℕ) : Prop :=
  readOnly op ∧ ∀ {w r c v q p} {d : D}, Table G x w r c v q p d → p+n < 2^w →
    ∀ i : Fin m, d.regs 3 = .inl i.val →
      ∃ e, ExecWithin w op d e b ∧ e.regs 9 = .inl (idx i).val ∧
        e.regs 8 = .inr (value i) ∧ e.regs 3 = .inl i.val ∧ Keep d e ∧ e.mem = d.mem

theorem contribute {idx : Fin m → Fin n} {value : Vec m} {op : Block} {y : Vec n}
    (eval : Contribution G x idx value op b) (tab : Table G x w r c v q p s)
    (room : p+n < 2^w) (data : Holds s p y) :
    ∃ t, ExecWithin w (scatter op) s t (1+(m*(b+7)+2)) ∧
      Writes w (scatter op) s p n ∧ Holds t p (y+Graph.gather idx value) ∧
      Keep s t ∧ Outside s t p n := by
  apply scatter_spec idx value y tab.ptr.toBounds tab.ptr.dest
    (by have := tab.left; omega) room.le data eval.1
  exact fun i _ keep rest => eval.2 (tab.keep keep rest) room i

def both (a b : Block) : Block := .seq (zeroScatter a) (scatter b)

theorem both_spec {a b : Block} {u y : Vec m} {i j : ℕ}
    (left : Contribution G x G.src u a i) (right : Contribution G x G.dst y b j)
    (tab : Table G x w r c v q p s) (cursor : s.regs 13 = .inl p)
    (rows : s.regs 14 = .inl n) (room : p+n < 2^w) :
    ∃ t, ExecWithin w (both a b) s t (4*n+m*(i+j+14)+10) ∧
      Writes w (both a b) s p n ∧ Holds t p (Graph.gather G.src u + Graph.gather G.dst y) ∧
      Outside s t p n := by
  have first := zeroScatter_spec (element := a) (b := m*(i+7)) (result := Graph.gather G.src u)
    cursor rows tab.ptr.one room
  have init := first (by
    intro d regs before zero
    have ht : Table G x w r c v q p d := tab.before
      (fun l hl => regs l (by simp at hl; simp [hl])) (fun j hj => before j (.inl hj))
    simpa only [zero_add] using contribute left ht room zero)
  obtain ⟨d,start,w₁,out,_,frame⟩ := init
  have ht := tab.before frame.reg (fun i hi => frame.mem i (by simp; omega))
  obtain ⟨t,run,w₂,answer,_,rest⟩ := contribute right ht room out
  refine ⟨_,(start.seq run).mono ?_,AtOps.seq start w₁ w₂,answer,
    fun i hi => (rest i hi).trans (frame.mem i (by simp; omega))⟩
  exact le_of_eq (by ring)

theorem sources (G : Graph n m) (x : Vec n) :
    Contribution G x G.src (G.flux x) (current 7 5) 12 := by
  refine ⟨rfl,?_⟩
  intro w r c v q p d t _ i idx
  obtain ⟨e,run,out⟩ := current_spec t i idx t.ptr.rows t.ptr.cols (by decide)
    (t.edges.row i) (t.edges.col i) t.left t.right
  exact ⟨e,run.within,out⟩

theorem targets (G : Graph n m) (x : Vec n) :
    Contribution G x G.dst (-G.flux x) (current 5 7) 12 := by
  refine ⟨rfl,?_⟩
  intro w r c v q p d t _ i idx
  obtain ⟨e,run,key,val,rest⟩ := current_spec t i idx t.ptr.cols t.ptr.rows (by decide)
    (t.edges.col i) (t.edges.row i) t.right t.left
  refine ⟨e,run.within,key,?_,rest⟩
  rw [val,Pi.neg_apply,Graph.flux,← mul_neg,neg_sub]
  rfl

def lapBody := both (current 7 5) (current 5 7)

theorem lap_spec (G : Graph n m) :
    Implements (.seq sparseSetup lapBody) G.cells G.lap.mulVecLin (fun _ => 4*n+38*m+18) := by
  rw [show 4*n+38*m+18 = 4*n+m*(12+12+14)+10+8 by omega]
  apply implements G (by decide)
  intro w r c v q p s x tab cursor rows room
  rw [show G.lap.mulVecLin x = G.lap *ᵥ x by rfl,G.lap_apply,G.transpose_apply]
  exact both_spec (sources G x) (targets G x) tab cursor rows room

/-- Square operators can have any runtime edge count. -/
structure Network (n k : ℕ) where
  square : n = k
  m : ℕ
  graph : Graph n m

def laplacian : Family Network where
  cells z := z.graph.cells
  inj := by
    rintro n k ⟨rfl,m,G⟩ ⟨_,l,H⟩ eq
    have e : G.cells.length = H.cells.length := congrArg List.length eq
    rw [Graph.cells_length,Graph.cells_length] at e
    obtain rfl : m = l := by omega
    rw [show G = H from Graph.cells_inj eq]
  action z := z.square ▸ z.graph.lap.mulVecLin
  cost {n _} z _ := 4*n+38*z.m+18
  code := .seq sparseSetup lapBody
  correct := by
    rintro n k ⟨rfl,m,G⟩
    exact lap_spec G

theorem lap_work : UniformComputableInO (Application.enc laplacian) vectorEnc
    (Application.result laplacian) (fun a => a.m+a.a.m) (· + 1)
    (fun a w => Cslib.WordRAM.logWidth 8 (a.extent laplacian) ≤ w) :=
  Application.work laplacian (c := 38) (by decide) (by decide)
    (fun a => by change 4*a.m+38*a.a.m+18+11 ≤ 38*(a.m+a.a.m+1); omega)

end
end GraphAlgorithms.Edges
