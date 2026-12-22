import Algorithms.Matrix.Freivalds.Check

/-! One trial uses three dense operator calls. The last overwrites Bx
after the computation of A(Bx). Only three vectors of scratch are needed. -/
namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open scoped Matrix

variable {n p q u w : ℕ} {s t : D} {A B C : Dense.Mat n n} {l : List Bool}

def stride (n : ℕ) := n*(n+1)+1
def second (n : ℕ) := 2+stride n
def third (n : ℕ) := second n+stride n
def firstBit (n : ℕ) := third n+stride n+1

theorem cells_length (A : Dense.Mat n n) : (Operator.rows.cells A).length = stride n :=
  Dense.rows_length A

structure Fixed (s : D) (A B C : Dense.Mat n n) (u : ℕ) : Prop extends Header s n where
  pa : s.regs 17 = .inl 2
  pb : s.regs 16 = .inl (second n)
  pc : s.regs 15 = .inl (third n)
  px : s.regs 18 = .inl u
  py : s.regs 19 = .inl (u+n)
  pz : s.regs 20 = .inl (u+n+n)
  first : OutputsSlice s.mem 2 (Operator.rows.cells A)
  middle : OutputsSlice s.mem (second n) (Operator.rows.cells B)
  last : OutputsSlice s.mem (third n) (Operator.rows.cells C)
  sep : firstBit n ≤ u

theorem Fixed.keep (h : Fixed s A B C u) (regs : ∀ i : Reg,
    Live i ∧ i.val ≤ 20 → t.regs i = s.regs i)
    (before : ∀ j < u, t.mem j = s.mem j) : Fixed t A B C u := by
  have space := h.sep
  unfold firstBit third second at space
  refine ⟨⟨(regs 0 (by decide)).trans h.zero,(regs 1 (by decide)).trans h.one,
    (regs 14 (by decide)).trans h.rows⟩,(regs 17 (by decide)).trans h.pa,
    (regs 16 (by decide)).trans h.pb,(regs 15 (by decide)).trans h.pc,
    (regs 18 (by decide)).trans h.px,(regs 19 (by decide)).trans h.py,
    (regs 20 (by decide)).trans h.pz,keepSlice h.first ?_,keepSlice h.middle ?_,
    keepSlice h.last ?_,h.sep⟩
  all_goals intro j hj; rw [cells_length] at hj; apply before
  · omega
  · unfold second; omega
  · unfold third second; omega

def products : Block :=
  .seq (.seq (invoke dense 14 16 18 19) (invoke dense 14 17 19 20))
    (invoke dense 14 15 18 19)

theorem products_spec {x : Vec n} (h : Fixed s A B C u) (data : Holds s u x)
    (room : u+n+n+n < 2^w) :
    ∃ t, ExecWithin w products s t (3*(n*(9*n+11)+11)) ∧
      Holds t (u+n+n) (A *ᵥ (B *ᵥ x)) ∧ Holds t (u+n) (C *ᵥ x) ∧
      Preserves s t ∧ Outside s t (u+n) (2*n) := by
  have space := h.sep
  unfold firstBit third second at space
  have sp : Space w n n (second n) u (u+n) (Operator.rows.cells B) :=
    ⟨by rw [cells_length]; unfold second; omega,le_rfl,by omega⟩
  obtain ⟨d,ab,z,-,saved,fr⟩ := Operator.compose (rows.correct B) (rows.correct A)
    h.toHeader h.pb h.pa h.px h.py h.pz sp (by rw [cells_length]; omega) le_rfl room
    h.middle h.first data
  have before (j : ℕ) (lt : j < u+n) : d.mem j = s.mem j := fr.mem _ (by simp; omega)
  have head := h.toHeader.keep saved
  have sc : Space w n n (third n) u (u+n) (Operator.rows.cells C) :=
    ⟨by rw [cells_length]; unfold third second; omega,le_rfl,by omega⟩
  have cm := keepSlice h.last (t := d) (fun i hi => before _ (by
    rw [cells_length] at hi; unfold third second; omega))
  obtain ⟨t,cx,-,y,keep,rest⟩ := Implements.invoke_spec (rows.correct C) (x := x) head head.rows
    ((saved 15 (by decide)).trans h.pc) ((saved 18 (by decide)).trans h.px)
    ((saved 19 (by decide)).trans h.py) (by decide) (by decide) (by decide) sc cm
    (fun i => (before _ (by omega)).trans (data i))
  refine ⟨t,(ab.seq cx).mono (by simp only [rows]; omega),
    fun i => (rest _ (by omega)).trans (z i),y,saved.trans keep,?_⟩
  intro j hj
  exact (rest _ (by omega)).trans (fr.mem _ (by simp; omega))

def measure : Block := .seq readBits (.seq products compareVec)

theorem measure_spec (h : Fixed s A B C u) (cur : s.regs 21 = .inl p)
    (tape : Bits s p l) (len : n ≤ l.length) (sep : p+l.length ≤ u) (room : u+n+n+n < 2^w) :
    ∃ t z, ExecWithin w measure s t (27*(n*n)+51*n+45) ∧ t.regs 11 = .inr z ∧
      (z = (0:ℝ) ↔ A *ᵥ (B *ᵥ vector n l) = C *ᵥ vector n l) ∧
      Preserves s t ∧ Outside s t u (3*n) := by
  obtain ⟨a,r,x,ka,fa⟩ := readBits_spec h.toHeader cur h.px tape len sep (by omega : u+n < 2^w)
  have ha := h.keep (t := a) (fun i hi => ka i hi.1)
    (fun i hi => fa i (.inl hi))
  obtain ⟨b,m,z,y,kb,fb⟩ := products_spec ha x room
  have saved := ka.trans kb
  obtain ⟨t,v,c,acc,eq,kt,mem⟩ := compareVec_spec (h.toHeader.keep saved)
    ((saved 20 (by decide)).trans h.pz) ((saved 19 (by decide)).trans h.py)
    z y room (by omega)
  refine ⟨_,_,(r.within.seq (m.seq c)).mono ?_,acc,eq,saved.trans kt,?_⟩
  · rw [Nat.mul_add n, mul_left_comm n 9]
    omega
  · intro j hj
    exact (congrFun mem j).trans ((fb _ (by omega)).trans (fa _ (by omega)))

end
end MatrixAlgorithms.Freivalds
