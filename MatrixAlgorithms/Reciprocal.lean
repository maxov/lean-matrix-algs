import MatrixAlgorithms.Total
import MatrixAlgorithms.Pointwise

/-! Build a reciprocal diagonal, with the exact convention 1 / 0 = 0.
The kernel can write to a fresh region or replace the source. -/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section
namespace Kernel

def reciprocal (src : Reg) : Block :=
  update (.seq (loadAt 9 10 src 3) (.seq (.op (.const 8 (.rational 1))) (checkedDiv 8 9 10)))

theorem reciprocal_spec {s : D} {n p q w : ℕ} {x : Vec n} {src : Reg}
    (head : Bounds s n) (dest : s.regs 4 = .inl p) (source : s.regs src = .inl q)
    (live : Protected src) (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (safe : q+n ≤ p ∨ p ≤ q) (hx : Holds s q x) :
    ∃ t, Exec w (reciprocal src) s t (1+(n*12+2)) ∧
      Writes w (reciprocal src) s p n ∧
      Holds t p (fun i => 1 / x i) ∧ Keep s t ∧ Outside s t p n := by
  apply update_spec (b := 7) head dest fit hp rfl
  intro i d h
  have read := exec_loadFieldAt (dst := 9) (tmp := 10) ((h.keep _ live).trans source)
    h.idx (by omega : q+i.val < 2^w) ((h.rest _ (by omega)).trans (hx i))
  let e := ((d.set 10 (.inl (q+i.val))).set 9 (.inr (x i))).set 8 (.inr 1)
  obtain ⟨t,run,value,frame⟩ := divide.2 w e 1 (x i) rfl rfl
  refine ⟨t,read.seq (exec_one.seq run),value,(frame.reg 3 (by decide)).trans h.idx,?_,frame.mem_eq⟩
  intro j hj
  obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hj
  refine (frame.reg _ (by simp [h8,h10])).trans ?_
  simp [e,Data.set,h8,h9,h10]

end Kernel
namespace Vector

def reciprocals (x : List ℝ) := x.map (fun v => 1 / v)

def reciprocalProgram : Block := .seq singleSetup (reciprocal 4)

theorem reciprocal_time : Realizes reciprocalProgram (entry vectorEnc) (slice 0 vectorEnc)
    reciprocals (fun x => 12*x.length+6) vectorFrame := by
  rintro w x _ ⟨wide,fit,rfl⟩
  have eq : vectorEnc.encode x = vectorEnc.encode (List.ofFn x.get) := by rw [List.ofFn_get]
  have h : OutputsSlice (initial (vectorEnc.encode x)).mem 0 (vectorEnc.encode (List.ofFn x.get)) :=
    eq ▸ initial_slice _
  have size := fit.1
  rw [eq,vector_length] at size
  obtain ⟨d,start,head,base,zero,data,mem⟩ := single_spec rfl h wide size
  obtain ⟨t,run,_,out,keep,rest⟩ := reciprocal_spec head base base (by decide)
    (by omega : x.length < 2^w) (by omega) (by omega) (by omega) data
  have len := (vector_slice.mp h).1
  have result : reciprocals x = List.ofFn (fun i => 1 / x.get i) := by
    change x.map (fun v => 1 / v) = List.ofFn ((fun v => 1 / v) ∘ x.get)
    rw [← List.map_ofFn,List.ofFn_get]
  refine ⟨t,(start.seq run).within.mono (by dsimp; omega),?_,?_⟩
  · rw [result]
    exact vector_result ((keep 0 (by decide)).trans zero) (by omega)
      ((rest 0 (by omega)).trans ((congrFun mem 0).trans len)) out
  intro n hn i hi
  have := Sum.inl.inj (len.symm.trans hn)
  exact (rest _ (by omega)).trans (congrFun mem _)

theorem reciprocal_work : RealComputableInO reciprocals (· + 1) List.length :=
  reciprocal_time.work (k := 8) (c := 12) (by decide) (by decide) (by decide)
    (entry_init vectorEnc _) (fun _ => by omega)

end Vector
end
end MatrixAlgorithms
