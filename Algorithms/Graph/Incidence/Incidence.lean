import Algorithms.Graph.Incidence.Layout
import Algorithms.Matrix.Operator.Application

/-! Oriented differences and currents. The first endpoint stays in
register 9, ready for a scatter to that vertex. -/
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {m n w r c v q p : ℕ} {G : Graph n m} {x : Vec n} {s : D}

def difference (a b : Reg) : Block :=
  .seq (loadAt 9 10 a 3) <| .seq (loadAt 8 10 12 9) <|
  .seq (loadAt 11 10 b 3) <| .seq (loadAt 11 10 12 11) (.op (.alu .sub 8 ![8,11]))

def current (a b : Reg) : Block :=
  .seq (difference a b) (.seq (loadAt 11 10 6 3) (.op (.alu .mul 8 ![11,8])))

theorem difference_spec {a b : Reg} {u t : Fin n} (i : Fin m)
    (left : s.regs a = .inl r) (right : s.regs b = .inl c) (safe : Protected b)
    (vec : s.regs 12 = .inl q) (idx : s.regs 3 = .inl i.val)
    (src : s.mem (r+i.val) = .inl u.val) (dst : s.mem (c+i.val) = .inl t.val)
    (data : Holds s q x) (hr : r+m ≤ 2^w) (hc : c+m ≤ 2^w) (hq : q+n ≤ 2^w) :
    ∃ e, Exec w (difference a b) s e 9 ∧ e.regs 9 = .inl u.val ∧
      e.regs 8 = .inr (x u - x t) ∧ e.regs 3 = .inl i.val ∧ Keep s e ∧ e.mem = s.mem := by
  have first := exec_loadWordAt (dst := 9) (tmp := 10) left idx
    (by omega : r+i.val < 2^w) (by omega : u.val < 2^w) src
  let d := (s.set 10 (.inl (r+i.val))).set 9 (.inl u.val)
  have l := exec_loadFieldAt (s := d) (dst := 8) (tmp := 10) (base := 12) (index := 9)
    (a := q) (i := u.val) (by exact vec) rfl (by omega : q+u.val < 2^w) (data u)
  let e := (d.set 10 (.inl (q+u.val))).set 8 (.inr (x u))
  obtain ⟨_,hb8,hb9,hb10,_⟩ := protected_ne safe
  have second := exec_loadWordAt (s := e) (dst := 11) (tmp := 10) (base := b) (index := 3)
    (a := c) (i := i.val) (by simp [e,d,Data.set,hb8,hb9,hb10,right]) (by exact idx)
    (by omega : c+i.val < 2^w) (by omega : t.val < 2^w) dst
  let f := (e.set 10 (.inl (c+i.val))).set 11 (.inl t.val)
  have g := exec_loadFieldAt (s := f) (dst := 11) (tmp := 10) (base := 12) (index := 11)
    (a := q) (i := t.val) (by exact vec) rfl (by omega : q+t.val < 2^w) (data t)
  refine ⟨_,first.seq (l.seq (second.seq (g.seq
    (exec_sub (dst := 8) (a := 8) (b := 11) (x := x u) (y := x t) rfl rfl)))),
    rfl,rfl,idx,?_,rfl⟩
  intro j hj
  obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hj
  simp [f,e,d,Data.set,h8,h9,h10,h11]

theorem current_spec {a b : Reg} {u t : Fin n} {l h : ℕ} (tab : Table G x w r c v q p s)
    (i : Fin m) (idx : s.regs 3 = .inl i.val)
    (left : s.regs a = .inl l) (right : s.regs b = .inl h) (safe : Protected b)
    (src : s.mem (l+i.val) = .inl u.val) (dst : s.mem (h+i.val) = .inl t.val)
    (hl : l+m ≤ p) (hh : h+m ≤ p) :
    ∃ e, Exec w (current a b) s e 12 ∧ e.regs 9 = .inl u.val ∧
      e.regs 8 = .inr (G.weight i * (x u - x t)) ∧ e.regs 3 = .inl i.val ∧
      Keep s e ∧ e.mem = s.mem := by
  obtain ⟨d,run,key,val,counter,k,mem⟩ := difference_spec i left right safe tab.ptr.vec idx
    src dst tab.data (hl.trans tab.fit.le) (hh.trans tab.fit.le) (tab.vector.trans tab.fit.le)
  have weight := exec_loadFieldAt (dst := 11) (tmp := 10) ((k 6 (by decide)).trans tab.ptr.weights)
    counter (by have := tab.weight; have := tab.fit; omega : v+i.val < 2^w)
    ((congrFun mem _).trans (tab.edges.weight i))
  refine ⟨_,run.seq (weight.seq (exec_mul (dst := 8) (a := 11) (b := 8)
    (x := G.weight i) (y := x u - x t) rfl (by exact val))),key,rfl,counter,?_,mem⟩
  intro j hj
  obtain ⟨_,h8,_,h10,h11⟩ := protected_ne hj
  simp [Data.set,h8,h10,h11,k j hj]

theorem incidence_spec (G : Graph n m) :
    Implements (.seq sparseSetup (update (difference 7 5))) G.cells G.incidence.mulVecLin
      (fun _ => 14*m+11) := by
  have eq : 14*m+11 = 1+(m*14+2)+8 := by omega
  rw [eq]
  apply implements G (by decide)
  intro w r c v q p s x tab _ _ room
  have out : G.incidence.mulVecLin x = fun i => x (G.src i) - x (G.dst i) :=
    funext (G.incidence_apply x)
  rw [out]
  suffices h : ∃ t, Exec w (update (difference 7 5)) s t (1+(m*14+2)) ∧
      Writes w (update (difference 7 5)) s p m ∧
      Holds t p (fun i => x (G.src i) - x (G.dst i)) ∧ Keep s t ∧ Outside s t p m by
    obtain ⟨t,run,wr,y,_,rest⟩ := h
    exact ⟨t,run.within,wr,y,rest⟩
  apply update_spec (b := 9) tab.ptr.toBounds tab.ptr.dest (by omega) room.le rfl
  intro i d h
  have a := tab.keep h.keep h.rest
  obtain ⟨e,run,_,val,idx,k,mem⟩ := difference_spec i a.ptr.rows a.ptr.cols (by decide)
    a.ptr.vec h.idx (a.edges.row i) (a.edges.col i) a.data
    (a.left.trans a.fit.le) (a.right.trans a.fit.le) (a.vector.trans a.fit.le)
  exact ⟨_,run,val,idx,k,mem⟩

def incidence : Family (fun m n => Graph n m) where
  cells := Graph.cells
  inj := fun h => Graph.cells_inj h
  action G := G.incidence.mulVecLin
  cost {m _} _ _ := 14*m+11
  code := .seq sparseSetup (update (difference 7 5))
  correct := incidence_spec

theorem incidence_work : UniformComputableInO (Application.enc incidence) vectorEnc
    (Application.result incidence) Application.m (· + 1)
    (fun a w => Cslib.WordRAM.logWidth 8 (a.extent incidence) ≤ w) :=
  Application.work incidence (c := 22) (by decide) (by decide)
    (fun a => by change 14*a.m+11+11 ≤ 22*(a.m+1); omega)

end
end GraphAlgorithms.Edges
