import Applications.Cut.Nonuniform.Solver.Binary.RAM
import Tests.Cut.Nonuniform.Rounding

/-! The path instance supplies just two weight tables and a confidence
parameter, including for the RAM initialization bounds. -/
namespace CutRAMTests
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM SC SC.Solver SC.Examples
open scoped RatTable

example (t : ℕ) : Tapes.Checked cap dem (WordRAM.logWidth 8 3) :=
  (RAM.reduction cap dem t (by decide +kernel) (by decide +kernel)
    ⟨0,2,by decide +kernel,by decide +kernel⟩).1

example : ComputableInPolyTime
    (fun t => (Table.table (point cap dem), RAM.parameters cap dem t))
    encUnary (encProd RatTable.enc (encList encUnary)) :=
  RAM.prepare_polyTime (d := fun _ => 3) (C := fun _ => cap) (D := fun _ => dem)
    (.const _) (.const _) (by polytime)

end CutRAMTests
