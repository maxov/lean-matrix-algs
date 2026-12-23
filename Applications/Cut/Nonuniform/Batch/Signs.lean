import Applications.Cut.Nonuniform.Batch.Ready
import Applications.Cut.Nonuniform.Supply.BitArrays

/-! A trial uses consecutive coordinate and scale signs. The array
stride is the sum of the factor dimension and the scale count. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}

variable {u : Fin a.m}

def tape (a : Input) := Tapes.rows a.m (tapeLength a.A) a.tape
def scores (a : Input) := Matrix.of fun u => fastSampler (factor a.A).2 (unpack a.A (tape a u))

def startBits (a : Input) (i : ℕ) := signs a+i*tapeLength a.A
def nextBits (a : Input) (i : ℕ) := startBits a i+(factor a.A).1
def row (a : Input) (i : ℕ) := rows a+i*a.n

theorem low_signs (a : Input) : low a.n ≤ signs a := by
  have := above a
  unfold signs dem cap destination
  omega

theorem bits_end (u : Fin a.m) : nextBits a u.val+scales a ≤ rows a := by
  have h := (Nat.mul_le_mul_right _ u.isLt).trans a.enough
  rw [Nat.succ_mul] at h
  rw [rows_eq,nextBits,startBits,add_assoc,add_assoc]
  exact Nat.add_le_add_left h _

theorem row_end (u : Fin a.m) : row a u.val+a.n ≤ rows a+a.m*a.n := by
  rw [row,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ u.isLt) _

theorem Fits.row (h : Fits w a) (u : Fin a.m) :
    BatchRAM.row a u.val+a.n < 2^w := (row_end u).trans_lt h.fits

theorem Fits.bits (h : Fits w a) (u : Fin a.m) :
    nextBits a u.val+scales a < 2^w :=
  (bits_end u).trans_lt ((Nat.le_add_right ..).trans_lt h.fits)

theorem read_bit (h : Ready s w a) (u : Fin a.m) (v : Fin (tapeLength a.A)) :
    s.mem (startBits a u.val+v.val) = .inl (tape a u v).toNat := by
  have lt := (finProdFinEquiv (u,v)).isLt.trans_le a.enough
  rw [tape,Tapes.rows,List.getElem?_eq_getElem lt]
  have eq : startBits a u.val+v.val = signs a+(finProdFinEquiv (u,v)).val := by
    change signs a+u.val*tapeLength a.A+v.val = signs a+(v.val+tapeLength a.A*u.val)
    ring
  rw [eq]
  exact (decode h.fit h.payload).bits _ lt

theorem first_bit (h : Ready s w a) (u : Fin a.m) (v : Fin (factor a.A).1) :
    s.mem (startBits a u.val+v.val) = .inl (TrialRAM.first a.A (tape a u) v).toNat :=
  read_bit h u (Fin.castAdd (scales a) v)

theorem second_bit (h : Ready s w a) (u : Fin a.m) (v : Fin (scales a)) :
    s.mem (nextBits a u.val+v.val) = .inl (TrialRAM.second a.A (tape a u) v).toNat := by
  rw [nextBits,add_assoc]
  exact read_bit h u (Fin.natAdd (factor a.A).1 v)

def locateRow : Prog :=
  .seq (.op (.alu .wordAdd 5 ![41,31])) <| .seq (.op (.alu .wordMul 5 ![47,5])) <|
  .seq (.op (.alu .wordAdd 5 ![44,5])) <| .seq (.op (.alu .wordAdd 33 ![5,41])) <|
  .seq (.op (.alu .wordMul 34 ![47,30])) <| .seq (.op (.alu .wordAdd 34 ![45,34])) <|
  .seq (.op (.const 6 (.word 3))) (.op (.const 7 (.rational 1)))

theorem locateRow_spec (h : Ready s w a) (idx : s.regs 47 = .inl u.val) :
    ∃ b, Exec w locateRow s b 8 ∧ Frame {5,6,7,33,34} ∅ s b ∧
      b.regs 5 = .inl (startBits a u.val) ∧ b.regs 33 = .inl (nextBits a u.val) ∧
      b.regs 34 = .inl (row a u.val) ∧ b.regs 6 = .inl 3 ∧ b.regs 7 = .inr 1 := by
  have fb := h.fit.bits u
  have fr := h.fit.row u
  have ft := h.fit.table
  have fi := u.isLt.trans h.fit.small
  unfold nextBits startBits at fb
  unfold row at fr
  unfold MeshRAM.table at ft
  have g : ∃ b, Exec w locateRow s b 8 ∧ b.regs 5 = .inl (startBits a u.val) ∧
      b.regs 33 = .inl (nextBits a u.val) ∧ b.regs 34 = .inl (row a u.val) ∧
      b.regs 6 = .inl 3 ∧ b.regs 7 = .inr 1 :=
    ⟨_,thenDo 7 (exec_wordAdd h.regs.len h.count h.fit.stride) <|
      thenDo 6 (exec_wordMul (i := u.val) (j := tapeLength a.A)
        (by exact idx) rfl fi h.fit.stride (by omega)) <|
      thenDo 5 (exec_wordAdd (u := signs a) (v := u.val*tapeLength a.A)
        (by exact h.regs.tape) rfl (by omega)) <|
      thenDo 4 (exec_wordAdd (u := startBits a u.val) (v := (factor a.A).1)
        rfl (by exact h.regs.len) (by unfold startBits; omega)) <|
      thenDo 3 (exec_wordMul (i := u.val) (j := a.n) (by exact idx) (by exact h.regs.dim)
        fi h.fit.dim (by omega)) <|
      thenDo 2 (exec_wordAdd (u := rows a) (v := u.val*a.n) (by exact h.regs.out) rfl (by omega)) <|
      thenDo 1 (exec_word (by omega : 3 < 2^w)) exec_one,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨b,run,out⟩ := g
  exact ⟨_,run,Frame.scratch run.within _ (by decide),out⟩

end SC.BatchRAM
