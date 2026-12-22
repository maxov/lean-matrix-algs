import Algorithms.Matrix.Vector.Total

/-! A left fold from zero. The accumulator stays in register 8, so the
same binary block works for pairwise updates and for reductions. -/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {op : Block} {b : ℕ} {f : ℝ → ℝ → ℝ}

namespace Kernel

def foldStep (op : Block) : Block :=
  .seq (loadAt 9 10 4 3) (.seq op (.op (.alu .wordAdd 3 ![3,1])))

def fold (op : Block) : Block :=
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 8 (.rational 0))) <|
    .loop (belowLength 3 2) (foldStep op)

theorem fold_spec {w p : ℕ} {s : D} (h : Binary op f b) (x : List ℝ)
    (head : Bounds s x.length) (base : s.regs 4 = .inl p)
    (fit : x.length < 2^w) (room : p+x.length ≤ 2^w) (data : Holds s p x.get) :
    ∃ t, Exec w (fold op) s t (x.length*(b+5)+4) ∧
      t.regs 8 = .inr (x.foldl f 0) ∧ Keep s t ∧ t.mem = s.mem := by
  let I (i : ℕ) (d : D) := Keep s d ∧ d.mem = s.mem ∧ d.regs 3 = .inl i ∧
    d.regs 8 = .inr ((x.take i).foldl f 0)
  have start : I 0 ((s.set 3 (.inl 0)).set 8 (.inr 0)) := by
    refine ⟨?_, rfl, rfl, by simp [Data.set]⟩
    intro l hl
    obtain ⟨h3,h8,_⟩ := protected_ne hl
    simp [Data.set,h3,h8]
  have step (i : ℕ) (d : D) (hd : I i d) (hi : i < x.length) :
      ∃ e, Exec w (foldStep op) d e (2+(b+1)) ∧ I (i+1) e := by
    obtain ⟨keep,mem,idx,acc⟩ := hd
    let a := (d.set 10 (.inl (p+i))).set 9 (.inr x[i])
    have load := exec_loadFieldAt (dst := 9) (tmp := 10) ((keep 4 (by decide)).trans base)
      idx (by omega : p+i < 2^w) ((congrFun mem _).trans (data ⟨i,hi⟩))
    obtain ⟨t,run,result,frame⟩ := h.2 w a _ x[i] acc rfl
    have index := (frame.reg 3 (by decide)).trans idx
    have one := (frame.reg 1 (by decide)).trans ((keep 1 (by decide)).trans head.one)
    have inc := exec_wordAdd (dst := 3) index one (by omega : i+1 < 2^w)
    refine ⟨_,load.seq (run.seq inc),?_,frame.mem_eq.trans mem,rfl,?_⟩
    · intro l hl
      obtain ⟨h3,h8,h9,h10,_⟩ := protected_ne hl
      refine (Function.update_of_ne h3 _ _).trans ((frame.reg _ (by simp [h8,h10])).trans ?_)
      simp [a,Data.set,h9,h10,keep l hl]
    · rw [List.take_succ_eq_append_getElem hi,List.foldl_append]
      exact result
  obtain ⟨t,loop,keep,mem,_,acc⟩ := scanExact 3 2 fit I
    (fun _ _ h => ⟨h.2.2.1,(h.1 2 (by decide)).trans head.len⟩) start step
  have init := exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)
  rw [show x.length*(b+5)+4 = 1+(1+(x.length*(2+(b+1)+2)+2)) by
    rw [show 2+(b+1)+2 = b+5 by omega]; omega]
  exact ⟨t,init.seq (exec_zero.seq loop),by simpa using acc,keep,mem⟩

end Kernel

namespace Vector
open Kernel

theorem fold_time (h : Binary op f b) :
    Realizes (scalarProgram 8 (Kernel.fold op)) (entry vectorEnc) (slice 0 encReal)
      (fun x => x.foldl f 0) (fun x => x.length*(b+5)+8) (Frame Set.univ {0}) := by
  apply reduction_time 8 (cost := fun x => x.length*(b+5)+4) List.length List.get (by simp)
  intro x w s head base fit room data
  obtain ⟨t,run,acc,keep,mem⟩ := fold_spec h x head base fit room data
  exact ⟨t,run.within,acc,keep,mem⟩

theorem fold_work (h : Binary op f b) (pc : (scalarProgram 8 (Kernel.fold op)).size < 2^8) :
    RealComputableInO (fun x : List ℝ => x.foldl f 0) (· + 1) List.length := by
  apply (fold_time h).work (k := 8) (c := b+9) (by decide) pc (by omega) (entry_init vectorEnc _)
  intro x
  rw [Nat.mul_comm x.length, Nat.mul_add (b+9), Nat.mul_one]
  have := Nat.mul_le_mul_right x.length (show b+5 ≤ b+9 by omega)
  omega

end Vector
end
end MatrixAlgorithms
