import MatrixAlgorithms.Freivalds
import MatrixAlgorithms.OperatorInput
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Convert one block of tape words, then compare real output vectors by
their squared distance. -/
namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open scoped Matrix

variable {n p q u w : ℕ} {s t : D} {A B C : Dense.Mat n n} {l : List Bool}

def Bits (s : D) (p : ℕ) (l : List Bool) :=
  ∀ i (hi : i < l.length), s.mem (p+i) = .inl l[i].toNat

def readBits : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 4 18)) <|
    update (.seq (loadAt 8 10 21 3) (.op (.alu .toField 8 ![8])))

theorem readBits_spec (h : Header s n) (cur : s.regs 21 = .inl p) (dst : s.regs 18 = .inl u)
    (tape : Bits s p l) (len : n ≤ l.length) (sep : p+l.length ≤ u) (room : u+n < 2^w) :
    ∃ t, Exec w readBits s t (8*n+5) ∧ Holds t u (vector n l) ∧ Preserves s t ∧
      Outside s t u n := by
  let a := (s.set 2 (.inl n)).set 4 (.inl u)
  let element : Block := .seq (loadAt 8 10 21 3) (.op (.alu .toField 8 ![8]))
  have atBit (j : Fin n) (d : D)
      (z : Prefix a u (fun i => .inr (vector n l i)) j.val d) :
      ∃ e, Exec w element d e 3 ∧ e.regs 8 = .inr (vector n l j) ∧
        e.regs 3 = .inl j.val ∧ Keep d e ∧ e.mem = d.mem := by
    have jl := j.isLt.trans_le len
    have v : l[j.val].toNat < 2^w := by
      have : l[j.val].toNat ≤ 1 := by cases l[j.val] <;> decide
      omega
    have cell : d.mem (p+j.val) = .inl l[j.val].toNat :=
      (z.rest _ (.inl (by omega))).trans (tape _ jl)
    have eq : vector n l j = ↑l[j.val].toNat := by
      simp [vector,Cslib.BitString.ofList,List.getD,List.getElem?_eq_getElem jl,Cslib.Probability.bit]
      cases l[j.val] <;> rfl
    rw [eq]
    refine ⟨_,thenDo 1 (exec_loadWordAt ((z.keep 21 (by decide)).trans cur) z.idx
      (by omega) v cell) (exec_toField (i := l[j.val].toNat) rfl v),rfl,z.idx,?_,rfl⟩
    intro i hi
    obtain ⟨_,e8,_,e10,_⟩ := protected_ne hi
    simp [Data.set,e8,e10]
  obtain ⟨t,run,_,out,_,rest⟩ := update_spec (w := w) (s := a) (v := vector n l)
    (p := u) ⟨h.one,rfl⟩ rfl (by omega) room.le rfl atBit
  have full : Exec w readBits s t (8*n+5) := by
    rw [show 8*n+5 = 1+(1+(1+(n*(3+3+2)+2))) by omega]
    exact (exec_copy h.rows (by omega)).seq ((exec_copy (n := u) (by exact dst) (by omega)).seq run)
  exact ⟨_,full,out,preserves full.within (by decide),rest⟩

def squareDiff : Block :=
  .seq (.op (.alu .sub 8 ![8,9])) (.op (.alu .mul 8 ![8,8]))

theorem squareDiff_spec : Binary squareDiff (fun x y => (x-y)^2) 2 := by
  refine ⟨rfl,?_⟩
  intro w d x y hx hy
  simp only [sq]
  refine ⟨_,thenDo 1 (exec_sub hx hy) (exec_mul (x := x-y) (y := x-y) rfl rfl),rfl,?_,fun _ _ => rfl⟩
  intro i hi
  simp at hi
  simp [Data.set,hi.1]

def compareVec : Block :=
  .seq (point 14 19 20) (reduce (.seq (pair 4) squareDiff))

theorem compareVec_spec {x y : Vec n} (h : Header s n)
    (left : s.regs 20 = .inl p) (right : s.regs 19 = .inl q)
    (hx : Holds s p x) (hy : Holds s q y) (hp : p+n < 2^w) (hq : q+n < 2^w) :
    ∃ t z, ExecWithin w compareVec s t (10*n+7) ∧ t.regs 11 = .inr z ∧
      (z = (0:ℝ) ↔ x = y) ∧ Preserves s t ∧ t.mem = s.mem := by
  obtain ⟨d,setup,bounds,r,lft,_,mem⟩ := point_spec h h.rows right left (by decide)
    (by decide) (by omega : n < 2^w) (by omega) (by omega)
  obtain ⟨t,run,out,_,same⟩ := reducePair_spec (x := x) (y := y) squareDiff_spec
    bounds lft r (by omega) hp.le hq.le (fun i => (congrFun mem _).trans (hx i))
    (fun i => (congrFun mem _).trans (hy i))
  have full : ExecWithin w compareVec s t (10*n+7) := (setup.within.seq run).mono (by omega)
  refine ⟨_,_,full,out,?_,preserves full (by decide),same.trans mem⟩
  simp [Finset.sum_sq_eq_zero_iff,sub_eq_zero,funext_iff]

end
end MatrixAlgorithms.Freivalds
