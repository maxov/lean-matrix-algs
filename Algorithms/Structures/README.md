# Data structures and traversal

Start with [pure sequence laws](../../Foundations/Sequence/) for invariants,
then choose a representation with the operations and costs your caller needs.
Use `lake build Structures` to check all the implementations.

* [Sequence](Sequence/) implements balanced trees, spine operations, path
  updates and minima. [SpineJoin](Sequence/SpineJoin.lean) uses
  [Unwind](../../Computation/Program/Unwind.lean) for paired pushes and returns.
* [Traversal](Traversal/) contains stacks, buckets, [union-find](Traversal/UnionFind.lean)
  and [discovery](Traversal/DiscoveryLoop.lean). The discovery theorem returns
  a cursor and encoded records. [ForestWalk](../Graph/FairFlow/ForestWalk.lean)
  uses them directly in its next scan.
* [ColumnScatter](ColumnScatter.lean) uses a stack and an overlay to
  maintain a sparse column. See [WordScatter](../Streams/WordScatter.lean)
  for direct writes with agreeing duplicate keys.
