import Algorithms.Graph.Incidence.Layout

/-! Signed and unsigned incidence on resident arrays. The first vertex
index stays in register 9 for a subsequent scatter. -/
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {m n w r c v q p : ℕ} {G : Graph n m} {x : Vec n} {s : D}

inductive Sign | plus | minus

def Sign.apply : Sign → ℝ → ℝ → ℝ
  | .plus => (· + ·)
  | .minus => (· - ·)

def Sign.code : Sign → Block
  | .plus => .op (.alu .add 8 ![8,11])
  | .minus => .op (.alu .sub 8 ![8,11])

theorem Sign.spec (sign : Sign) {x y : ℝ} (a : s.regs 8 = .inr x) (b : s.regs 11 = .inr y) :
    Exec w sign.code s (s.set 8 (.inr (sign.apply x y))) 1 := by
  cases sign
  · exact exec_add a b
  exact exec_sub a b

def combine (sign : Sign) (a b : Reg) : Block :=
  .seq (loadAt 9 10 a 3) <| .seq (loadAt 8 10 12 9) <|
  .seq (loadAt 11 10 b 3) <| .seq (loadAt 11 10 12 11) sign.code

def weighted (sign : Sign) (a b : Reg) : Block :=
  .seq (combine sign a b) (.seq (loadAt 11 10 6 3) (.op (.alu .mul 8 ![11,8])))

theorem combine_spec (sign : Sign) {a b : Reg} {u t : Fin n} (i : Fin m)
    (left : s.regs a = .inl r) (right : s.regs b = .inl c) (safe : Protected b)
    (vec : s.regs 12 = .inl q) (idx : s.regs 3 = .inl i.val)
    (src : s.mem (r+i.val) = .inl u.val) (dst : s.mem (c+i.val) = .inl t.val)
    (data : Holds s q x) (hr : r+m ≤ 2^w) (hc : c+m ≤ 2^w) (hq : q+n ≤ 2^w) :
    ∃ e, Exec w (combine sign a b) s e 9 ∧ e.regs 9 = .inl u.val ∧
      e.regs 8 = .inr (sign.apply (x u) (x t)) ∧ e.regs 3 = .inl i.val ∧ Keep s e ∧ e.mem = s.mem := by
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
    (sign.spec (x := x u) (y := x t) rfl rfl)))),
    rfl,rfl,idx,?_,rfl⟩
  intro j hj
  obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hj
  simp [f,e,d,Data.set,h8,h9,h10,h11]

theorem weighted_spec (sign : Sign) {a b : Reg} {u t : Fin n} {l h : ℕ} (tab : Table G x w r c v q p s)
    (i : Fin m) (idx : s.regs 3 = .inl i.val)
    (left : s.regs a = .inl l) (right : s.regs b = .inl h) (safe : Protected b)
    (src : s.mem (l+i.val) = .inl u.val) (dst : s.mem (h+i.val) = .inl t.val)
    (hl : l+m ≤ p) (hh : h+m ≤ p) :
    ∃ e, Exec w (weighted sign a b) s e 12 ∧ e.regs 9 = .inl u.val ∧
      e.regs 8 = .inr (G.weight i * (sign.apply (x u) (x t))) ∧ e.regs 3 = .inl i.val ∧
      Keep s e ∧ e.mem = s.mem := by
  obtain ⟨d,run,key,val,counter,k,mem⟩ := combine_spec sign i left right safe tab.ptr.vec idx
    src dst tab.data (hl.trans tab.fit.le) (hh.trans tab.fit.le) (tab.vector.trans tab.fit.le)
  have weight := exec_loadFieldAt (dst := 11) (tmp := 10) ((k 6 (by decide)).trans tab.ptr.weights)
    counter (by have := tab.weight; have := tab.fit; omega : v+i.val < 2^w)
    ((congrFun mem _).trans (tab.edges.weight i))
  refine ⟨_,run.seq (weight.seq (exec_mul (dst := 8) (a := 11) (b := 8)
    (x := G.weight i) (y := sign.apply (x u) (x t)) rfl (by exact val))),key,rfl,counter,?_,mem⟩
  intro j hj
  obtain ⟨_,h8,_,h10,h11⟩ := protected_ne hj
  simp [Data.set,h8,h10,h11,k j hj]

end
end GraphAlgorithms.Edges
