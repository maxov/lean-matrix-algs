# Frontier contribution candidates

[The comparison](docs/history/PROGRESS.md#frontier-comparison) records the revisions examined. Two small changes have no application-specific assumptions. They can be reviewed separately. Neither requires the operator layout or the exact-real machine.

## Tail recursion on structured programs

Propose `CslibFrontier.Computability.Program.TailRec`. The [mathematical recursion](Algorithms/Foundations/Recursion/TailRec.lean) contains a Boolean guard, successor and decreasing natural rank. Its cost fold supports amortization and leaves the terminal credit intact. [The execution rule](Algorithms/Machine/Program/Recursion.lean) uses Frontier's `ExecWithin.loop_iter` and `loop_exit`. Separate proofs for accepted and rejected tests cover partial instruction sets. The rule charges the reached states even if the user has no closed form for the number of iterations.

The [GenericRAM specialization](Algorithms/Machine/RAM/Recursion.lean) and [sparsest-cut application](Algorithms/Cut/Uniform/LocalSearch/Work.lean) stay here. The rank in that application may exceed the machine word range.

## GenericRAM frames and scratch registers

Propose `CslibFrontier.Computability.GenericRAM.Frame`. [Frames](Algorithms/Machine/Memory/Frame.lean) express agreement at exit. The [syntax checks](Algorithms/Machine/Memory/Scratch.lean) use Frontier's enumeration of operations to check which registers survive. A scratch check also excludes stores. The [cut evaluator](Algorithms/Cut/Uniform/LocalSearch/Score.lean) uses this to preserve caller state across two loops. An exit frame alone allows temporary changes. For applications requiring store confinement this project separately uses `WritesIn`.

## Reproduce the patch

From the project root after a build, run

```sh
lake env python3 scripts/frontier-patch.py > /tmp/matrix-frontier.patch &&
git -C .lake/packages/cslib-frontier apply --check /tmp/matrix-frontier.patch
```

The generator combines each pair of files, drops the internal imports, moves the declarations to the target namespace and type-checks both modules with automatic implicit variables disabled. It emits the patch only after both checks pass. This leaves the checkout untouched. The generated patch contains new files only. The module paths were unoccupied in both examined trees. Neither `Program.Structured` nor `GenericRAM.Structured` changed between them. The checked environment is the pin.

Before a public submission, confirm author attribution, license headers, upstream naming, root imports and lint requirements with the maintainers and test against the target checkout. No patch has been sent. Keep the linked calls, application encodings and optimization-specific contracts local until their interfaces have more users.
