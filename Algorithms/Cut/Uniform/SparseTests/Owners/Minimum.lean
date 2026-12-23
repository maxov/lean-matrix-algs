import Algorithms.Cut.Uniform.SparseTests.Owners.Sizes
import Algorithms.Matrix.Vector.Argmin
import Algorithms.Machine.Algebraic.Order

/-! Turn the boundary sums into expansion scores in place. The denominator
is positive for every listed test. Ties go to the first packed index. -/
noncomputable section
namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n q w p r : ℕ} {s : D} {x y : Vec q}

def scores (n : ℕ) (x y : Vec q) : Vec q := fun i => x i / balances n y i

def ratio : Block :=
  .seq (pair 4) <| .seq (.op (.alu .sub 10 ![12,9])) <| .seq (takeMin 9 10)
    (.op (.alu .div 8 ![8,9]))

theorem scores_spec (h : Bounds s q) (cap : s.regs 4 = .inl p)
    (counts : s.regs 5 = .inl r) (size : s.regs 12 = .inr (n : ℝ))
    (room : p+q < 2^w) (fit : r+q ≤ 2^w) (sep : p+q ≤ r)
    (a : Holds s p x) (b : Holds s r y) (pos : ∀ i, 0 < balances n y i) :
    ∃ t, Exec w (update ratio) s t (13*q+3) ∧ Holds t p (scores n x y) ∧
      Keep s t ∧ Outside s t p q := by
  have call : ∃ t, Exec w (update ratio) s t (1+(q*(8+3+2)+2)) ∧
      Writes w (update ratio) s p q ∧ Holds t p (scores n x y) ∧
      Keep s t ∧ Outside s t p q := by
    apply update_spec h cap (by omega) room.le rfl
    intro i d pre
    have read := pair_spec ((pre.keep 4 (by decide)).trans cap)
      ((pre.keep 5 (by decide)).trans counts) pre.idx
      (by omega : p+i.val < 2^w) (by omega : r+i.val < 2^w)
      ((pre.rest _ (by omega)).trans (a i)) ((pre.rest _ (by omega)).trans (b i))
    have sub := exec_sub (s := loaded d (p+i.val) (r+i.val) (x i) (y i)) (w := w)
      (a := 12) (b := 9) (dst := 10) (x := (n : ℝ)) (y := y i)
      (by exact (pre.keep 12 (by decide)).trans size) rfl
    obtain ⟨u,mn,key,fr⟩ := takeMin_spec (s := (loaded d (p+i.val) (r+i.val) (x i) (y i)).set 10
      (.inr ((n : ℝ)-y i))) (a := 9) (b := 10) (x := y i) (y := (n : ℝ)-y i) w rfl rfl
    have div := exec_div (s := u) (w := w) (a := 8) (b := 9) (dst := 8)
      (x := x i) (y := balances n y i) (fr.reg 8 (by decide)) key (pos i).ne'
    have go : Exec w ratio d (u.set 8 (.inr (scores n x y i))) 8 :=
      read.seq (sub.seq (mn.seq div))
    have frame := Frame.scratch go.within {8,9,10} (by decide)
    refine ⟨_,go,rfl,(frame.reg 3 (by decide)).trans pre.idx,?_,frame.mem_eq⟩
    intro j hj
    obtain ⟨_,a,b,c,_⟩ := protected_ne hj
    exact frame.reg j (by simp [a,b,c])
  obtain ⟨t,run,_,out,keep,rest⟩ := call
  exact ⟨t,by rw [show 13*q+3 = 1+(q*(8+3+2)+2) by omega]; exact run,out,keep,rest⟩

def minimum : Block := .seq (update ratio) argmin

theorem minimum_spec (h : Bounds s q) (cap : s.regs 4 = .inl p)
    (counts : s.regs 5 = .inl r) (size : s.regs 12 = .inr (n : ℝ))
    (room : p+q < 2^w) (fit : r+q ≤ 2^w) (sep : p+q ≤ r)
    (a : Holds s p x) (b : Holds s r y) (pos : ∀ i, 0 < balances n y i) (ne : 0 < q) :
    ∃ t, Exec w minimum s t (22*q+8) ∧
      t.regs 8 = .inl (Order.firstMin (scores n x y) ne).val ∧
      t.regs 11 = .inr (scores n x y (Order.firstMin (scores n x y) ne)) ∧ Outside s t p q := by
  obtain ⟨d,go,out,keep,rest⟩ := scores_spec h cap counts size room fit sep a b pos
  obtain ⟨t,scan,key,val⟩ := argmin_pair_spec (w := w)
    ⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len⟩
    ((keep 4 (by decide)).trans cap) (by omega) room.le out ne
  rw [show 22*q+8 = 13*q+3+(9*q+5) by omega]
  exact ⟨_,go.seq scan,key,val,fun j hj =>
    (congrFun (Frame.scratch scan.within Set.univ (by decide)).mem_eq j).trans (rest j hj)⟩

end UniformCut.SparseTests.Owners
