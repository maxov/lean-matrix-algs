import Computation.Bits.Compilation.RAM.BinaryCell

/-! Conversion, cancellation of common factors and exact binary division.
The field arithmetic uses the total inverse convention. The agreement
theorem with a RAM instruction only applies on successful inputs. -/
namespace Tests.Bits.BinaryCell
open BitComplexity.Wire BitComplexity.Wire.RAM BitComplexity.Wire.RAM.Binary
open Turing.MultiTapeTM

#guard reduce (true,47,(3,9),8) == (true,47,-2/3)
#guard step .div (field (-2/3)) (field (4/9)) == field (-3/2)
#guard step .div (field 2) (field 0) == field 0
#guard step .wordDiv (word (2^512+5)) (word (2^256)) == word (2^256)
#guard step .wordMod (word (2^512+5)) (word (2^256)) == word 5
#guard test .lt (field (-1/3)) (field (-1/4))

theorem multiply_polyTime : ComputableInPolyTime (fun p : Cell × Cell => reduce (scalar .mul p.1 p.2))
    (encProd Cell.encWire Cell.encWire) enc := wire_step_polyTime .mul
theorem compareWords_polyTime : ComputableInPolyTime (fun p : Cell × Cell => RAM.compare .wordLt p.1 p.2)
    (encProd Cell.encWire Cell.encWire) encBool := wire_test_polyTime .wordLt

end Tests.Bits.BinaryCell
