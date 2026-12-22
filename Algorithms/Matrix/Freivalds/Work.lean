import Algorithms.Matrix.Freivalds.Input

/-! A fixed exact-real verifier with a supplied Boolean tape. -/
namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open scoped Matrix

variable {n p q u w : ℕ} {s t : D} {A B C : Dense.Mat n n} {l : List Bool}

def program : Block := .seq setup (.seq loop (.op (.store 18 23)))

def price (x : Input) := used x * fee x.n + 19

variable {x : Input}

theorem save (ptr : s.regs 18 = .inl u) {b : Bool} (val : s.regs 23 = .inl b.toNat)
    (room : u < 2^w) (wide : 1 < 2^w) :
    ∃ t, Exec w (.op (.store 18 23)) s t 1 ∧ slice 18 encBool w b t ∧
      t.regs 21 = s.regs 21 ∧ Frame (M := real) ∅ {u} s t := by
  have ok : admissible (K := ℝ) w (.inl b.toNat) = true :=
    decide_eq_true (show b.toNat < 2^w by cases b; exact Nat.two_pow_pos w; exact wide)
  have wr := Exec.store (k := w) (x := s) (addr := 18) (src := 23) (a := u)
    (by simp [address,ptr,room]) (by rw [val]; exact ok)
  refine ⟨_,wr,⟨u,ptr,room,by simp; omega,?_,?_⟩,rfl,Frame.write ..⟩
  · simp [OutputsSlice,Data.write,val]
  · simpa using ok

theorem measured (h : ready w x s) :
    ∃ t, ExecWithin w program s t (price x) ∧ slice 18 encBool w (verify x) t ∧
      t.regs 21 = .inl (firstBit x.n + used x*x.n) ∧ Outside s t (base x) (3*x.n+1) := by
  obtain ⟨d,st,hd,cur,count,flag,tape,mem⟩ := setup_spec h
  obtain ⟨_,_,fit,room⟩ := h
  obtain ⟨e,run,he,out,pos,val⟩ := loop_spec hd cur count flag tape x.enough le_rfl room fit
  have wide : 1 < 2^w := by
    unfold base firstBit third second at room
    omega
  obtain ⟨t,wr,ok,keep,last⟩ := save he.px val (by omega : base x < 2^w) wide
  refine ⟨t,(st.within.seq (run.seq wr.within)).mono (by unfold price used; omega),
    ok,keep.trans pos,?_⟩
  intro i hi
  exact (last.mem i (by simp; omega)).trans ((out i (by omega)).trans (congrFun mem i))

theorem cap (x : Input) : used x ≤ x.k ∧ used x * x.n ≤ x.k * x.n ∧
    price x+1 ≤ 53*(1+x.k*(x.n*x.n+x.n+1)) := by
  have count : used x ≤ x.k := Tape.blocks_le _ _ _
  refine ⟨count,Nat.mul_le_mul_right _ count,?_⟩
  have le := Nat.mul_le_mul_right (fee x.n) count
  unfold price fee at *
  rw [Nat.mul_add x.k,Nat.mul_add x.k,mul_left_comm x.k 27,mul_left_comm x.k 51] at le
  rw [Nat.mul_add x.k,Nat.mul_add x.k,Nat.mul_one]
  omega

theorem computes : Realizes program ready (slice 18 encBool) verify price
    (fun s t => ∃ x, OutputsSlice s.mem 0 (enc.encode x) ∧ Outside s t (base x) (3*x.n+1)) := by
  intro w x s h
  obtain ⟨_,run,out,-,fr⟩ := measured h
  exact ⟨_,run,out,x,h.2.1,fr⟩

theorem work : UniformComputableInO enc encBool verify
    (fun x => 1+x.k*(x.n*x.n+x.n+1)) id
    (fun x w => Cslib.WordRAM.logWidth 8 (volume x) ≤ w) :=
  computes.workAt (c := 53) (by decide) (by decide)
    (fun _ _ hw _ => init hw) (fun x => (cap x).2.2)

theorem executes (hw : Cslib.WordRAM.logWidth 8 (volume x) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (program.program 18) (.initList (.inl 0) (enc.encode x))
      (encBool.encode (verify x)) j ∧ j ≤ price x+1 :=
  computes.executesSlice (init hw) (lt_of_lt_of_le (by decide : program.size < 2^8)
    (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))

/-- Live verifier, charged only for trials reached on this tape. -/
alias verify_call := measured

/-- Through halt on an encoded input and supplied tape. -/
alias verify_run := executes

/-- Worst-case cap, independent of whether the product is correct. -/
alias verify_work := work

theorem zero_trials (hw : Cslib.WordRAM.logWidth 8 (volume x) ≤ w) (z : x.k = 0) :
    used x = 0 ∧ ExecutesSlice (M := real) w (program.program 18)
      (.initList (.inl 0) (enc.encode x)) [.inl 1] 20 := by
  obtain ⟨d,st,h,_,count,flag,-⟩ := setup_spec (init hw)
  rw [z] at count
  have stop : Exec w loop d d 2 :=
    .loop_exit ((belowLength_eval (Nat.two_pow_pos w) le_rfl h.zero count).trans (by simp))
  have room := (init hw).2.2.2
  obtain ⟨t,wr,out,-⟩ := save (b := true) h.px flag (by omega : base x < 2^w)
    (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (space_of_width hw).1; omega)
  exact ⟨by unfold used; rw [z]; rfl, out.halt (st.seq (stop.seq wr))
    (lt_of_lt_of_le (by decide : program.size < 2^8)
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))⟩

end
end MatrixAlgorithms.Freivalds
