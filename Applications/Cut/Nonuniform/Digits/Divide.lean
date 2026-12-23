import Applications.Cut.Nonuniform.Digits.Repeat
import Applications.Cut.Nonuniform.Mesh.Setup

/-! Divide a nonnegative integer in a rational register by four. Subtracting
three before taking the ceiling also handles a final digit below four. -/
namespace SC.Digits
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open SC.MeshRAM (slots)

variable {w p a k i : ℕ} {s b t : Scores.State} {z q : ℚ}

structure Live (s : Scores.State) (p a : ℕ) (z : ℚ) : Prop extends Output s p z where
  three : s.regs 17 = .inr 3
  four : s.regs 18 = .inr 4
  arg : s.regs 19 = .inr (a : ℚ)

def input : Block :=
  .seq (.op (.alu .sub 20 ![19,17])) (.op (.alu .div 20 ![20,18]))

def leftover : Block :=
  .seq (.op (.alu .mul 21 ![18,23])) (.op (.alu .sub 21 ![19,21]))

def divide : Block :=
  .seq input (.seq (IntegerSearch.ceil slots) leftover)

theorem mod_eq (a : ℕ) : (a : ℚ) - 4*(↑(a/4 : ℕ) : ℚ) = (a%4 : ℕ) := by
  apply sub_eq_iff_eq_add.mpr
  exact_mod_cast (Nat.mod_add_div a 4).symm

theorem divide_spec {B : ℕ} (w : ℕ) (h : Live s p a z) (le : a ≤ B) :
    ∃ d, ExecWithin w divide s d (2+(MeshRAM.round B+2)) ∧
      d.regs 21 = .inr ((a%4 : ℕ) : ℚ) ∧ d.regs 23 = .inr ((a/4 : ℕ) : ℚ) ∧
      Frame {20,21,22,23,24,25,26} ∅ s d := by
  have prep : ∃ b, Exec w input s b 2 ∧ b.regs 20 = .inr (((a : ℚ)-3)/4) :=
    ⟨_,thenDo 1 (exec_sub h.arg h.three) (exec_div (x := (a : ℚ)-3) (y := 4) rfl
      (by exact h.four) (by norm_num)),rfl⟩
  obtain ⟨b,start,arg⟩ := prep
  have f := Frame.scratch start.within {20} (by decide)
  obtain ⟨c,up,val,g⟩ := MeshRAM.round_spec w arg (show ⌈((a : ℚ)-3)/4⌉₊ ≤ B from
    (quarter a).trans_le ((Nat.div_le_self _ _).trans le))
  rw [quarter] at val
  have four := (g.reg 18 (by decide)).trans ((f.reg 18 (by decide)).trans h.four)
  have num := (g.reg 19 (by decide)).trans ((f.reg 19 (by decide)).trans h.arg)
  have rest : ∃ d, Exec w leftover c d 2 ∧ d.regs 21 = .inr ((a%4 : ℕ) : ℚ) ∧
      d.regs 23 = .inr ((a/4 : ℕ) : ℚ) := by
    refine ⟨_,thenDo 1 (exec_mul four val)
      (exec_sub (x := (a : ℚ)) (y := 4*↑(a/4 : ℕ)) (by exact num) rfl),?_,val⟩
    simp [Data.set,mod_eq]
  obtain ⟨d,sub,rem,out⟩ := rest
  have run : ExecWithin w divide s d (2+(MeshRAM.round B+2)) := start.within.seq (up.seq sub.within)
  exact ⟨d,run,rem,out,Frame.scratch run _ (by decide)⟩

def advance : Block :=
  .seq (.op (.alu .add 16 ![16,16])) (.op (.alu .add 19 ![23,15]))

def body : Block := .seq divide (.seq emit advance)

def bodyCost (B : ℕ) := 2+(MeshRAM.round B+2)+(17+2)

theorem body_spec {B : ℕ} (h : Live s p a z) (le : a ≤ B) (fit : p+a%4 < 2^w) :
    ∃ d, ExecWithin w body s d (bodyCost B) ∧ Live d (p+a%4) (a/4) (z+z) ∧
      Wrote s d p (List.replicate (a%4) z) := by
  obtain ⟨b,run,rem,next,f⟩ := divide_spec w h le
  have out : Output b p z :=
    ⟨(f.reg 13 (by decide)).trans h.ptr,(f.reg 1 (by decide)).trans h.inc,
      (f.reg 15 (by decide)).trans h.zero,(f.reg 27 (by decide)).trans h.unit,
      (f.reg 16 (by decide)).trans h.val⟩
  obtain ⟨c,put,all⟩ := emit_spec out rem fit
  have keep (i : Fin 28) (hi : i ≠ 13 ∧ i ≠ 21) : c.regs i = b.regs i :=
    Frame.reg_of_untouched put.within i (by
      simp [emit,emitOne,Cslib.Program.Code.ops,Frame.destination,hi.1.symm,hi.2.symm])
  have v := (keep 16 (by decide)).trans out.val
  have zero := (keep 15 (by decide)).trans out.zero
  have x := (keep 23 (by decide)).trans next
  have ptr : c.regs 13 = .inl (p+a%4) := by simpa using all.ptr
  have move : ∃ d, Exec w advance c d 2 ∧ d.regs 16 = .inr (z+z) ∧
      d.regs 19 = .inr ((a/4 : ℕ) : ℚ) := by
    refine ⟨_,thenDo 1 (exec_add v v)
      (exec_add (x := ((a/4 : ℕ) : ℚ)) (y := 0) (by exact x) (by exact zero)),rfl,?_⟩
    simp [Data.set]
  obtain ⟨d,step,y,q⟩ := move
  have g := Frame.scratch step.within {16,19} (by decide)
  have write := all.before f.mem_eq
  refine ⟨_,run.seq ((put.within.mono (show 5*(a%4)+2 ≤ 17 by omega)).seq step.within),
    ⟨⟨(g.reg 13 (by decide)).trans ptr,
      (g.reg 1 (by decide)).trans ((keep 1 (by decide)).trans out.inc),
      (g.reg 15 (by decide)).trans zero,
      (g.reg 27 (by decide)).trans ((keep 27 (by decide)).trans out.unit),y⟩,
      (g.reg 17 (by decide)).trans ((keep 17 (by decide)).trans ((f.reg 17 (by decide)).trans h.three)),
      (g.reg 18 (by decide)).trans ((keep 18 (by decide)).trans ((f.reg 18 (by decide)).trans h.four)),
      q⟩,(g.reg 13 (by decide)).trans write.ptr,?_,?_⟩
  · rw [g.mem_eq]; exact write.cell
  · rw [g.mem_eq]; exact write.other

end SC.Digits
