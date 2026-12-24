import Computation.Bits.Compilation.RAM.ReadCell

/-! Read arbitrary unary wire cells, keeping the fields of an unreduced
fraction even when its tag indicates a word. -/
namespace BitComplexity.Wire.RAM.Cell
open Turing.MultiTapeTM

example : readWithRest [false,true,false,true,true,false,true,false,false,true] =
    ((false,1,(2,1),0),[true]) := by decide +kernel
example : readPrefix [] = (false,0,(0,0),0) := by decide +kernel
example : readPrefix [true,false,true,true] = (true,0,(2,0),0) := by decide +kernel

theorem neighboring_cells (a b : Cell) : readWithRest (encode a ++ encode b) = (a,encode b) :=
  readWithRest_append _ _

theorem negativePart_polyTime : ComputableInPolyTime (fun c : Cell => c.2.2.1.2) encWire encNat :=
  ofWire_polyTime.snd'.snd'.fst'.snd'

end BitComplexity.Wire.RAM.Cell
