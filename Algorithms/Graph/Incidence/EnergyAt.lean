import Algorithms.Graph.Incidence.WeightedAt
import Algorithms.Matrix.Vector.Dot

/-! Evaluate the Laplacian quadratic form from resident arrays.
This scan keeps the running sum in register 11 and writes no memory. -/
noncomputable section
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w r c p v q : ℕ} {G : Graph n m} {x : Vec n} {s : D}

def edgeEnergy : Block :=
  .seq (loadAt 9 10 7 3) <| .seq (loadAt 8 10 12 9) <|
  .seq (loadAt 9 10 5 3) <| .seq (loadAt 9 10 12 9) <|
  .seq (.op (.alu .sub 8 ![8,9])) <| .seq (.op (.alu .mul 8 ![8,8])) <|
  .seq (loadAt 9 10 6 3) (.op (.alu .mul 8 ![9,8]))

theorem edgeEnergy_spec (tab : Table G x w r c v q p s) (i : Fin m)
    (idx : s.regs 3 = .inl i.val) :
    ∃ t, ExecWithin w edgeEnergy s t 13 ∧
      t.regs 8 = .inr (G.weight i * (x (G.src i)-x (G.dst i))^2) ∧
      t.regs 3 = .inl i.val ∧ t.regs 11 = s.regs 11 ∧ Keep s t ∧ t.mem = s.mem := by
  have hr := tab.left
  have hc := tab.right
  have hv := tab.weight
  have hq := tab.vector
  have room := tab.fit
  let u := G.src i
  let z := G.dst i
  have a := exec_loadWordAt (dst := 9) (tmp := 10) tab.ptr.rows idx
    (by omega : r+i.val < 2^w) (by omega : u.val < 2^w) (tab.edges.row i)
  let s₁ := (s.set 10 (.inl (r+i.val))).set 9 (.inl u.val)
  have b := exec_loadFieldAt (s := s₁) (dst := 8) (tmp := 10) (base := 12) (index := 9)
    (a := q) (i := u.val) (by exact tab.ptr.vec) rfl (by omega : q+u.val < 2^w) (tab.data u)
  let s₂ := (s₁.set 10 (.inl (q+u.val))).set 8 (.inr (x u))
  have d := exec_loadWordAt (s := s₂) (dst := 9) (tmp := 10) (base := 5) (index := 3)
    (a := c) (i := i.val) (by exact tab.ptr.cols) (by exact idx)
    (by omega : c+i.val < 2^w) (by omega : z.val < 2^w) (tab.edges.col i)
  let s₃ := (s₂.set 10 (.inl (c+i.val))).set 9 (.inl z.val)
  have e := exec_loadFieldAt (s := s₃) (dst := 9) (tmp := 10) (base := 12) (index := 9)
    (a := q) (i := z.val) (by exact tab.ptr.vec) rfl (by omega : q+z.val < 2^w) (tab.data z)
  let s₄ := (s₃.set 10 (.inl (q+z.val))).set 9 (.inr (x z))
  let y := x u-x z
  let s₅ := (s₄.set 8 (.inr y)).set 8 (.inr (y*y))
  have wt := exec_loadFieldAt (s := s₅) (dst := 9) (tmp := 10) (base := 6) (index := 3)
    (a := v) (i := i.val) (by exact tab.ptr.weights) (by exact idx)
    (by omega : v+i.val < 2^w) (tab.edges.weight i)
  rw [sq]
  refine ⟨_,(a.seq (b.seq (d.seq (e.seq ((exec_sub (x := x u) (y := x z) rfl rfl).seq
    ((exec_mul (x := y) (y := y) rfl rfl).seq
      (wt.seq (exec_mul (x := G.weight i) (y := y*y) rfl rfl)))))))).within,
    rfl,idx,rfl,?_,rfl⟩
  intro j hj
  obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hj
  simp [s₅,s₄,s₃,s₂,s₁,Data.set,h8,h9,h10]

def energyAt (m r c v q p : ℕ) : Block :=
  .seq (weightedArgs m r c v q p) (reduce edgeEnergy)

theorem energyAt_spec (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (data : Holds s v G.weight) (vec : Holds s q x)
    (hr : r+m ≤ p) (hc : c+m ≤ p) (hv : v+m ≤ p) (hq : q+n ≤ p) (one : 1 < 2^w)
    (room : p < 2^w) :
    ∃ t, ExecWithin w (energyAt m r c v q p) s t (17*m+11) ∧
      t.regs 11 = .inr (G.energy x) ∧ t.mem = s.mem := by
  obtain ⟨d,init,tab,mem⟩ := weightedArgs_spec (G := G) rows cols data vec hr hc hv hq one room
  obtain ⟨t,run,val,_,rest⟩ := reduce_spec (element := edgeEnergy) (b := 13)
    (fun i => G.weight i * (x (G.src i) - x (G.dst i))^2) tab.ptr.toBounds (by omega : m < 2^w)
    (fun i _ keep eq idx => edgeEnergy_spec (tab.keep (a := 0) keep (fun j _ => congrFun eq j)) i idx)
  rw [G.energy_eq]
  exact ⟨t,(init.within.seq run).mono (by omega),val,rest.trans mem⟩

end GraphAlgorithms.Edges
