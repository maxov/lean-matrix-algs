import Computation.Bits.Compilation.RAM.Cells
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Read one unary wire cell and write its tag and four binary naturals.
Preserve every field, including redundant numerator parts and unused padding.
Running time and work space are polynomial in the original wire length. -/
namespace BitComplexity.Wire.RAM.Cell
open Turing.MultiTapeTM

abbrev encBinary :=
  encProd encBool (encProd encNat (encProd (encProd encNat encNat) encNat))

private def readNat (w : Word) : ℕ × Word :=
  let n := w.idxOf false
  (n, w.drop (n+1))

private theorem readNat_append (n : ℕ) (tail : Word) :
    readNat (unary n ++ tail) = (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [readNat,Prod.mk.injEq] at ih
    simpa [readNat,unary,ih.1] using ih.2

/-- An absent tag is false. Missing fields read as zero. A final run
of true bits is counted as if terminated by a false bit at end of input. -/
def readWithRest (w : Word) : Cell × Word :=
  let v := readNat (w.drop 1)
  let p := readNat v.2
  let m := readNat p.2
  let d := readNat m.2
  ((w.getD 0 false, v.1, (p.1,m.1), d.1), d.2)

theorem readWithRest_append (c : Cell) (tail : Word) :
    readWithRest (encode c ++ tail) = (c,tail) := by
  rcases c with ⟨tag,v,⟨p,m⟩,d⟩
  change readWithRest (([tag] ++ (unary v ++ ((unary p ++ unary m) ++ unary d))) ++ tail) = _
  simp only [readWithRest,List.append_assoc,List.cons_append,List.nil_append,List.drop_succ_cons,
    List.drop_zero,readNat_append]
  rfl

def readPrefix (w : Word) := (readWithRest w).1

theorem readPrefix_append (c : Cell) (tail : Word) : readPrefix (encode c ++ tail) = c :=
  congrArg Prod.fst (readWithRest_append c tail)

@[simp] theorem readPrefix_encode (c : Cell) : readPrefix (encode c) = c := by
  simpa using readPrefix_append c []

theorem encode_injective : Function.Injective (Format.encode (X := Cell)) :=
  Function.LeftInverse.injective readPrefix_encode

def encWire : Cell ↪ List Bool := ⟨Format.encode, encode_injective⟩

section Complexity
open ComputableInPolyTime

private theorem readNat_polyTime : ComputableInPolyTime readNat encBits (encProd encNat encBits) := by
  have hn := idxOfWithInput bitsToList (const false)
  exact (unary_to_binary.comp hn).prod (bitsDropWithInput id' (unary_succ.comp hn))

theorem readWithRest_polyTime :
    ComputableInPolyTime readWithRest encBits (encProd encBinary encBits) := by
  have hv := readNat_polyTime.comp (bitsDropWithInput id' (const 1))
  have hp := readNat_polyTime.comp hv.snd'
  have hm := readNat_polyTime.comp hp.snd'
  have hd := readNat_polyTime.comp hm.snd'
  exact ((bitsGetDWithInput id' (const 0) false).prod
    (hv.fst'.prod ((hp.fst'.prod hm.fst').prod hd.fst'))).prod hd.snd'

theorem readPrefix_polyTime : ComputableInPolyTime readPrefix encBits encBinary :=
  readWithRest_polyTime.fst'

theorem ofWire_polyTime : ComputableInPolyTime (fun c : Cell => c) encWire encBinary := by
  have raw : ComputableInPolyTime (Format.encode (X := Cell)) encWire encBits :=
    .of_eq fun _ => rfl
  exact (readPrefix_polyTime.comp raw).of_enc_eq fun c =>
    congrArg encBinary (readPrefix_encode c).symm

end Complexity
end BitComplexity.Wire.RAM.Cell
