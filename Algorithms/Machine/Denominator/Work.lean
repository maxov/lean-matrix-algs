module
public import Algorithms.Machine.Denominator.Reduced
public import Algorithms.Machine.Rational.Transfer
public import Algorithms.Machine.Algebraic.Function
public import Algorithms.Machine.Algebraic.Array

/-! Standalone denominator extraction. The input is a single field cell.
No numerator, denominator or height accompanies it. -/
@[expose] public section
namespace RAMLib.Algebraic.Denominator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

def slots : Fin 7 ↪ Fin 9 :=
  ⟨fun i => ⟨i.val+1,by omega⟩,fun i j e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))⟩

def code : Code (ordered ℚ) 9 :=
  .seq (.op (.load 1 0)) (.seq (program slots 8) (.op (.store 0 8)))

def size (x : ℚ) := Nat.clog 2 (limit x)
def answer (x : ℚ) : ℚ := x.den

def entry : Rep (ordered ℚ) 9 ℚ :=
  fun _ x s => s.regs 0 = .inl 0 ∧ s.mem 0 = .inr x

theorem realizes : Realizes code entry (slice 0 Rational.scalar) answer
    (fun x => 1+(cost x+1)) (fun _ _ => True) := by
  rintro w x s ⟨zero,cell⟩
  have load := exec_read (dst := 1) zero cell (Nat.two_pow_pos w) rfl
  obtain ⟨a,run,val⟩ := program_spec (s := s.set 1 (.inr x)) (x := x)
    (u := slots) (acc := 8) w rfl (by decide)
  have safe : (0 : Fin 9) ∉ insert (8 : Fin 9) (Set.range slots) := by
    intro bad
    rcases Set.mem_insert_iff.mp bad with e|⟨i,e⟩
    · exact (by decide : (0 : Fin 9) ≠ 8) e
    · exact Nat.succ_ne_zero i.val (congrArg Fin.val e)
  obtain ⟨d,write,out,_⟩ := storeScalar 0 8 w (answer x) a
    ⟨((frame run).reg _ safe).trans zero,val⟩
  exact ⟨_,load.within.seq (run.seq write),out,trivial⟩

theorem work : UniformComputableInOLogWord Rational.scalar Rational.scalar answer size
    (fun b => (b+1)^2) := by
  apply realizes.work (by decide : 0 < 8) (by decide) (by decide : 0 < 26)
  · intro a w _ _
    rw [Rational.scalar,encField_encode]
    exact ⟨rfl,rfl⟩
  · intro a
    unfold size
    have h := bound a
    have p : 0 < (Nat.clog 2 (limit a)+1)^2 := Nat.pow_pos (Nat.succ_pos _)
    omega

end RAMLib.Algebraic.Denominator
