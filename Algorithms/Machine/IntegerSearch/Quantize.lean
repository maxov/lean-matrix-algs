module
public import Algorithms.Machine.IntegerSearch.Rounded

/-! Clamp a field value to a range and round it up in units of the
lower endpoint. Both the clipped and integer values remain available. -/
@[expose] public section
namespace RAMLib.Algebraic.IntegerSearch
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {r : ℕ} {s : Data (ordered K) r} {u : Fin 7 ↪ Fin r} {arg low high : Fin r}
    {x a b : K}

def quantize (u : Fin 7 ↪ Fin r) (arg low high : Fin r) : Code (ordered K) r :=
  .seq (takeMax arg low) <| .seq (takeMin arg high) <|
    .seq (.op (.alu .div (u 0) ![arg,low])) (ceil u)

theorem quantize_spec (w : ℕ) (hx : s.regs arg = .inr x) (ha : s.regs low = .inr a)
    (hb : s.regs high = .inr b) (pos : 0 < a) (lo : low ≠ arg) (hi : high ≠ arg)
    (safe : ∀ i, arg ≠ u i) :
    let y := min (max x a) b
    let n := ⌈y / a⌉₊
    ∃ d, Exec w (quantize u arg low high) s d (5+ceilCost n) ∧
      d.regs arg = .inr y ∧ d.regs (u 3) = .inr (n : K) ∧
      Frame {arg,u 0,u 1,u 2,u 3,u 4,u 5,u 6} ∅ s d := by
  intro y n
  obtain ⟨p,first,v,f⟩ := takeMax_spec w hx ha
  obtain ⟨q,second,z,g⟩ := takeMin_spec w v ((f.reg high (by simp [hi])).trans hb)
  have scale := (g.reg low (by simp [lo])).trans ((f.reg low (by simp [lo])).trans ha)
  have div := exec_div (dst := u 0) (w := w) z scale pos.ne'
  let t := q.set (u 0) (.inr (y/a))
  have val : t.regs (u 0) = .inr (y/a) := by simp [t,Data.set]
  obtain ⟨d,last,out⟩ := ceil_spec (u := u) w val
  have run : Exec w (quantize u arg low high) s d (5+ceilCost n) := by
    rw [show 5+ceilCost n = 2+(2+(1+ceilCost n)) by omega]
    exact first.seq (second.seq (div.seq last))
  refine ⟨_,run,?_,out,?_⟩
  · rw [(ceil_frame last.within).reg arg (by simp [safe])]
    simpa [t,Data.set,safe,y] using z
  apply Frame.scratch run.within
  simp [quantize,takeMin,takeMax,replaceIf,ceil,init,locate,grow,widenStep,narrow,halve,
    probe,Cslib.Program.Code.ops,Frame.destination]

end RAMLib.Algebraic.IntegerSearch
