import SparsestCut.Nonuniform.Batch.Work
import AlgorithmTests.NonuniformCut.Examples

namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

-- The first trial has tied endpoints and fails. The second succeeds.
-- All trailing words are outside the six-bit prefix.
def path : Input :=
  ⟨GramRAM.symmetric Examples.Q (by decide +kernel) 1 (by unfold Small; decide +kernel),
    2,Examples.cap,Examples.dem,([true,false,true,true,true,true] ++
      List.replicate (2*tapeLength Examples.Q) false),by
        simp only [List.length_append,List.length_replicate]
        exact Nat.le_add_left ..⟩

#guard List.ofFn (scores path ⟨0,by decide⟩) == [0,-1/64,0]
#guard List.ofFn (scores path ⟨1,by decide⟩) == [0,1/64,1/32]
#guard answer path == [0,1,1]

def empty : Input :=
  ⟨path.toInput,0,path.C,path.D,[],by simp⟩

#guard answer empty == [0,0,0]
#guard budget path+1 == 13971234
#guard space path == 3494
#guard program.size == 758

end SC.BatchRAM
