import Algorithms.Matrix.Dense.MulVec

open MatrixAlgorithms Cslib.GenericRAM.Algebraic

example (a : Dense.Input) : Dense.mulVec a = List.ofFn (fun i => dotProduct (a.A i) a.x) :=
  Dense.mulVec_eq a

example : RealComputableInO Dense.mulVec (· + 1) Dense.size := Dense.mulVec_work
