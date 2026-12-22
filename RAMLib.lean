module

public import AlgorithmMath.Foundations
public import RAMLib.Algebraic.Allocation
public import RAMLib.Algebraic.Negation
public import RAMLib.Algebraic.Region
public import RAMLib.Algebraic.Routine
public import RAMLib.Algebraic.Search
public import RAMLib.Algebraic.Stride
public import RAMLib.Algebraic.Transfer
public import RAMLib.Denominator.Work
public import RAMLib.GenericRAM.Bounds
public import RAMLib.GenericRAM.Footprint
public import RAMLib.GenericRAM.Peak
public import RAMLib.GenericRAM.Recursion
public import RAMLib.GenericRAM.Registers
public import RAMLib.Randomized.Tally
public import RAMLib.Randomized.Rejection
public import RAMLib.Randomized.Space
public import RAMLib.Randomized.Expectation
public import RAMLib.IntegerSearch.Floor
public import RAMLib.IntegerSearch.Count
public import RAMLib.Rational.Block
public import RAMLib.Sampling.Law
public import RAMLib.Sampling.Prefix
public import RAMLib.Sampling.SharedTape
public import RAMLib.Sampling.Words.Client
public import RAMLib.Sampling.Weighted.Law

/-!
# Verified programs on CSLib Frontier

`RAMLib.Program` proves instruction-set independent rules. `GenericRAM`
tracks register and memory effects. `Algebraic` specializes these to
field operations, arrays and encoded results. Follow `Algebraic.Negation`
for a first program and `Sampling.Law` for a probabilistic contract.
-/
