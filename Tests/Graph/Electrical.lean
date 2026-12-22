import Algorithms.Graph.Electrical.Work
import Algorithms.Graph.Examples.Theory.Path

namespace GraphAlgorithms.Electrical
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w p : ℕ} {s t : D} {G : Graph n m} {x y : Vec n} {S : Finset (Fin n)}

def pathQuery : Instance := ⟨4,3,path,left⟩

theorem path_answer :
    answer pathQuery =
      (List.ofFn pathVoltage,List.ofFn (![1/7,3/7,1/7] : Vec 3),3/7) := by
  unfold answer pathQuery
  dsimp only
  rw [path_voltage,path_current,← escape,path_escape]

theorem path_program (B : ShiftedSolver) (pc : B.program.size < 2^w)
    (room : B.extent 4 3 < 2^w) :
    ∃ t, ExecutesSlice (M := real) w (B.program.program 16)
      (.initList (.inl 0) (inputEnc.encode pathQuery))
      (outputEnc.encode (List.ofFn pathVoltage,List.ofFn (![1/7,3/7,1/7] : Vec 3),3/7)) t ∧
      t ≤ B.setupCost 4 3+(B.callCost 4 3+119)+1 := by
  have h : B.input w pathQuery (initial (inputEnc.encode pathQuery)) := ⟨rfl,initial_slice _,room⟩
  rw [← path_answer]
  exact B.computes.executesSlice h pc

theorem path_dense :
    ∃ t, ExecutesSlice (M := real) 10 (dense.program.program 16)
      (.initList (.inl 0) (inputEnc.encode pathQuery))
      (outputEnc.encode (List.ofFn pathVoltage,List.ofFn (![1/7,3/7,1/7] : Vec 3),3/7)) t ∧
      t ≤ 4269 :=
  path_program dense (by decide) (by decide)

end
end GraphAlgorithms.Electrical
