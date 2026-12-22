import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Vector.Kernel
import Algorithms.Matrix.Core.Copy

/-! Prepare a masked weighted split in scratch memory. Keep the three
source columns available to the caller, including the unmasked weights. -/
noncomputable section
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n p q z w r : ℕ} {s t : D} {x d m : Vec n}

def applyMask : Block := .seq (.op (.copy 4 22)) (diagonal 23)

theorem applyMask_spec (h : Bounds s n) (out : s.regs 22 = .inl z)
    (mask : s.regs 23 = .inl p) (src : s.regs 5 = .inl q)
    (ml : p+n ≤ z) (dl : q+n ≤ z ∨ q = z) (room : z+n < 2^w)
    (mv : Holds s p m) (dv : Holds s q d) :
    ∃ t, ExecWithin w applyMask s t (n*10+4) ∧ Holds t z (m*d) ∧ Outside s t z n := by
  have dst := exec_copy (dst := 4) out (by omega : z < 2^w)
  let u := s.set 4 (.inl z)
  obtain ⟨t,go,_,v,_,fr⟩ := diagonal_spec (s := u) (lhs := 23) (out := z) (p := p) (q := q)
    ⟨h.one,h.len⟩ mask src rfl (by decide) room.le (by omega) (by omega) (by omega)
    (.inl ml) (by omega) mv dv
  refine ⟨t,(dst.within.seq go.within).mono (by omega),?_,fr⟩
  rwa [show (Matrix.diagonal m).mulVec d = m*d from
    funext fun i => Matrix.mulVec_diagonal m d i] at v

def maskInput : Block :=
  .seq applyMask <| .seq (.op (.alu .wordAdd 4 ![22,2])) <| .seq (Kernel.copy 18) <|
  .seq (.op (.copy 5 4)) (.op (.copy 4 22))

theorem maskInput_spec (h : Bounds s n) (out : s.regs 22 = .inl z)
    (mask : s.regs 23 = .inl p) (src : s.regs 5 = .inl q) (key : s.regs 18 = .inl r)
    (ml : p+n ≤ z) (dl : q+n ≤ z) (xl : r+n ≤ z) (room : z+n+n < 2^w)
    (mv : Holds s p m) (dv : Holds s q d) (xv : Holds s r x) :
    ∃ t, ExecWithin w maskInput s t (n*17+10) ∧
      t.regs 4 = .inl z ∧ t.regs 5 = .inl (z+n) ∧
      Holds t z (m*d) ∧ Holds t (z+n) x ∧ Outside s t z (n+n) := by
  obtain ⟨v,go,val,fr⟩ := applyMask_spec h out mask src ml (.inl dl) (by omega : z+n < 2^w) mv dv
  have keep := Frame.saved go
  have base := (keep 22 (by decide)).trans out
  have len := (keep 2 (by decide)).trans h.len
  have next := exec_wordAdd (dst := 4) base len (by omega : z+n < 2^w)
  let u := v.set 4 (.inl (z+n))
  have hd : Bounds u n := ⟨(keep 1 (by decide)).trans h.one,len⟩
  have keys : Holds u r x := fun i => (fr _ (by omega)).trans (xv i)
  obtain ⟨a,cp,_,data,k,f⟩ := Kernel.copy_spec (src := 18) (p := z+n) (q := r)
    (z := fun i => .inr (x i)) hd rfl ((keep 18 (by decide)).trans key) (by decide)
    (by omega : n < 2^w) room.le (by omega) (.inl (by omega)) keys (fun _ => by simp [admissible])
  have right := exec_copy (dst := 5) (a := 4) (s := a) (n := z+n)
    (k 4 (by decide)) (by omega : z+n < 2^w)
  have left := exec_copy (dst := 4) (a := 22) (s := a.set 5 (.inl (z+n))) (n := z)
    ((k 22 (by decide)).trans base) (by omega : z < 2^w)
  exact ⟨_,(go.seq (next.within.seq (cp.within.seq (right.within.seq left.within)))).mono
    (by omega),rfl,rfl,fun i => (f _ (by omega)).trans (val i),data,
    fun j hj => (f _ (by omega)).trans (fr _ (by omega))⟩

end MatrixAlgorithms.Tournament
