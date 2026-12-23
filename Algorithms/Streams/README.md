# Algorithms on records

A stream algorithm specifies a transformation of a sequence of records.
[Computation.Record](../../Computation/Record/) provides the cursor,
iteration, read and write rules that implement it.

| Task | Contract |
|---|---|
| Keep the selected records in order | [Select](Select.lean) |
| Collect records by index | [Gather](Gather.lean) |
| Interleave three columns as triples | [Interleave](Interleave.lean) |
| Pair each entry with the first entry | [Broadcast](Broadcast.lean) |
| Read one field from each record | [Project](Project.lean) |
| Write words to indexed locations | [WordScatter](WordScatter.lean) |

For example, [GroupStream](../Matrix/Indexed/GroupStream.lean) consumes
the broadcast operation. Word scatter allows repeated keys when the values
agree. Check that hypothesis before using it for an update.

Use `lake build Streams` and the `RAMLib.Algebraic` namespace.
