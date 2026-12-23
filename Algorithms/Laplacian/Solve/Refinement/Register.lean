import Algorithms.Laplacian.Solve.Refinement.Residual
import Algorithms.Machine.RAM.Prefix

/-! Check an answer against a threshold saved in register 24.
The dimension is read from the returned vector, so no solver scratch
register other than the result pointer needs to survive. -/
namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {s : Data real 25} {w p : ℕ} {τ : ℝ} {a : Problem}

def putThreshold : Code real 25 :=
  .seq (.op (.load 14 17)) <|
  .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.alu .wordAdd 4 ![17,1])) <|
  .seq (.op (.alu .wordAdd 4 ![4,14])) <|
  .seq (.op (.alu .wordAdd 4 ![4,14])) (storeAt 24 4 4 14)

theorem putThreshold_spec {n : ℕ} (ptr : s.regs 17 = .inl p) (dim : s.mem p = .inl n)
    (target : s.regs 24 = .inr τ) (fit : thresholdAt p n < 2^w) :
    ∃ t, Exec w putThreshold s t 7 ∧ t.regs 17 = .inl p ∧
      t.mem (thresholdAt p n) = .inr τ ∧ ∀ j, j < thresholdAt p n → t.mem j = s.mem j := by
  unfold thresholdAt at fit
  refine ⟨_,thenDo 6 (exec_read ptr dim (by omega) (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 5 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 4 (exec_wordAdd (u := p) (v := 1) (by exact ptr) rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := p+1) (v := n) rfl rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := p+1+n) (v := n) rfl rfl (by omega))
      (exec_storeFieldAt (a := p+1+n+n) (i := n) (x := τ) rfl rfl fit (by decide)
        (by exact target)),ptr,Function.update_self ..,?_⟩
  exact fun _ hj => Function.update_of_ne hj.ne _ _

def verifyRegister : Code real 25 :=
  .seq putThreshold (rename (initial (by decide : 24 ≤ 25)) verify)

theorem verifyRegister_spec {y : Vec a.n} (sys : OutputsSlice s.mem 0 (enc.encode a))
    (ptr : s.regs 17 = .inl p) (data : OutputsSlice s.mem p (vectorEnc.encode (List.ofFn y)))
    (target : s.regs 24 = .inr τ) (sep : cache a ≤ p) (fit : thresholdAt p a.n < 2^w) :
    ∃ t, ExecWithin w verifyRegister s t (7+checkTime a.n a.m) ∧
      slice 17 checkedEnc w (List.ofFn y,verdict a y τ) t := by
  let f := Registers.initial (by decide : 24 ≤ 25)
  have dim : s.mem p = .inl a.n := by
    rw [vector_cells,outputsSlice_cons] at data
    exact data.1
  obtain ⟨u,init,last,cell,keep⟩ := putThreshold_spec ptr dim target fit
  have front : OutputsSlice (view f u).mem 0 (enc.encode a) := by
    intro i hi
    exact (keep _ (by rw [Refinement.size] at hi; unfold thresholdAt; omega)).trans (sys i hi)
  have vec : OutputsSlice (view f u).mem p (vectorEnc.encode (List.ofFn y)) := by
    intro i hi
    exact (keep _ (by rw [vector_length] at hi; unfold thresholdAt; omega)).trans (data i hi)
  obtain ⟨v,run,out,_⟩ := verify_spec (s := view f u) front last vec cell sep fit
  obtain ⟨t,call,eq,_⟩ := invokeWithin (x := u) (by decide : 24 ≤ 25) run
  rw [← eq] at out
  exact ⟨t,init.within.seq call,out⟩

end
end GraphAlgorithms.Refinement
