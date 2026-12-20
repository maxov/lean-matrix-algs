# GraphAlgorithms

`import GraphAlgorithms` provides the weighted graph definitions and verified programs on CSLib Frontier's exact-real RAM. The graph has n vertices and m stored edges. Each edge has two endpoints and a nonnegative real weight. Parallel edges count separately, loops contribute zero to energy, and the vertex vector includes isolated vertices.

| Mathematical function | Theorem | Instructions including halt |
| --- | --- | --- |
| ∑ Rᵢ fᵢ² | [`flowEnergy_work`](FlowEnergy.lean) | ≤ 10m + 11 |
| xᵀLx | [`energy_work`](Energy.lean) | ≤ 17m + 12 |
| Boundary capacity of a cut | [`Cut.capacity_work`](Energy.lean) | ≤ 17m + 12 |
| Capacity, smaller side size and expansion | [`Cut.score_work`](CutScore.lean) | ≤ 17m + 6n + 25 |

[Flow energy](FlowEnergy.lean) uses the 24-register vector layout with two length-prefixed lists. The first contains resistances and the second contains signed flows. The [reduction](../MatrixAlgorithms/Dot.lean) reads each pair once. It accepts zero resistances and needs no graph endpoints. Only the final scalar store changes memory.

The graph energy and cut programs use 12 registers and one tagged memory. The input occupies 3m + n + 2 cells in order, starting at address zero. It contains m, the triples (source, destination, weight), n and the n vector values. The entire encoding must fit. For a cut, the vector is the supplied zero-one membership indicator. Converting an unordered vertex list to that vector would require extra work.

## Reusing an implementation

[The graph identity](Basic.lean) rewrites xᵀLx as a sum over edges. [The cut identity](Cut.lean) specializes the same expression to capacity. The [view rule](../RAMLib/Algebraic/Function.lean) then reuses the energy bound without changing the machine input or output.

```lean
import GraphAlgorithms
open GraphAlgorithms Cslib.GenericRAM.Algebraic

example : RealComputableInO (fun a : Cut.Instance => a.graph.energy (Cut.indicator a.side))
    (· + 1) Cut.Instance.m := by
  simp_rw [Cut.energy_eq_capacity]
  exact Cut.capacity_work
```

For a full score, [a second scan](Balance.lean) counts the selected vertices. [The final block](CutScore.lean) compares that count with its complement and proves the smaller size positive before dividing. `Cut.Instance.valid` excludes empty and full sides. `Cut.score_spec` permits writes only at addresses 0, 1 and 2, which receive capacity, balance encoded as a real and expansion. `Cut.score_run` includes assembly and halt. [The checks](Checks.lean) cover both comparison paths, parallel edges, a self-loop, an edgeless graph and rejection of improper cuts.

[UniformCut](../UniformCut/Score.lean) uses the score theorem for its list-based objective. [NonuniformCut](../NonuniformCut/Graph.lean) uses the capacity theorem for a sparse ordered-pair cost. These bounds cover evaluating a supplied cut. Finding a cut requires a separate proof.

## Calling energy with live data

`energyAt_spec` accepts any memory containing the encoded input at address zero. Supply a fitting destination in register 11. The routine sets up the two zero registers, scans the edges and writes the result in at most 17m + 13 instructions. It leaves all other cells unchanged, so a destination outside the input preserves it for later calls. The [nonuniform cut objective](../NonuniformCut/Graph.lean) uses this contract on both trivial and proper sides.

## Other graph programs

`import GraphAlgorithms.Banked` loads the [banked applications](Banked.lean), including Laplacian products, elimination, sampling and sweeps. Their `RealRAM` theorems retain the original storage, time and randomness guarantees. The graph type, Laplacian and cut definitions are shared with the Frontier programs.

```sh
lake build GraphAlgorithms
lake env lean --run Replay.lean GraphAlgorithms
```
