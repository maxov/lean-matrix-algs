# Shared cut mathematics

[Theory](Theory/) provides [certificates](Theory/Certificate.lean),
[finite sums](Theory/FiniteSum.lean) and [sweep arguments](Theory/Sweep.lean).
These proofs use the `UniformCut` namespace and require no machine imports.
Use `lake build Common` to check them independently.

Keep the [uniform](../../../Applications/Cut/Uniform/) and
[nonuniform](../../../Applications/Cut/Nonuniform/) reductions separate.
Put a shared argument here when its hypotheses are independent of both
controllers.
