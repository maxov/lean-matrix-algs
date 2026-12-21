import SparsestCut.Nonuniform.Trial.Row
import AlgorithmTests.NonuniformCut.Examples

namespace SC.TrialRAM
open SC.Examples

#guard List.ofFn (score (distances path) ![0,1,2] (fun _ => true)) == [0,1/64,1/32]
#guard List.ofFn (score (distances path) ![0,1,2] (fun _ => false)) == [0,-1/64,-1/32]
#guard List.ofFn (score (fun _ _ : Fin 2 => 0) ![2,5] (fun _ => true)) == [0,0]
#guard rowCost (distances path) == 9435
#guard row.size == 287

end SC.TrialRAM
