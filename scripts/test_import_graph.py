"""Small compiled-import fixtures, including families inside Computation."""
import unittest

from import_graph import check_boundaries


class BoundaryTests(unittest.TestCase):
    def test_storage_and_parameters(self):
        check_boundaries({
            "Computation.Parameters.Calls": ["Computation.Random.Online.Trace"],
            "Computation.Random.Online.Trace": ["Computation.RAM.Realization"],
            "Computation.Storage.Exchange.Borrow": ["Computation.Storage.Journal.Append"],
            "Computation.Storage.Journal.Append": ["Computation.Record.Basic"],
            "Computation.Record.Basic": ["Computation.RAM.Realization"],
            "Computation.RAM.Realization": ["CslibFrontier.Computability.GenericRAM.Structured"],
        })

    def test_inverted_dependencies(self):
        for src, dst in [
            ("Computation.RAM.Loop", "Algorithms.Streams.WordScatter"),
            ("Computation.Record.Basic", "Computation.Storage.Journal.Append"),
            ("Computation.Bits.Turing.Cost", "Computation.Random.Sampling.Law"),
            ("Computation.Random.Sampling.Law", "Computation.Bits.Turing.Cost"),
            ("Algorithms.Cut.Common.Theory.Sweep", "Applications.Cut.Uniform.Theory"),
            ("Computation.Program.Map", "Theory"),
            ("Applications.Cut.Uniform.Setup", "Computation.Record"),
            ("Foundations.Sequence.Tail", "Computation.Program.Map"),
        ]:
            with self.subTest(src=src, dst=dst), self.assertRaisesRegex(ValueError, "Forbidden import"):
                check_boundaries({src: [dst], dst: []})

    def test_indirect_edge_is_identified(self):
        with self.assertRaisesRegex(ValueError, "Computation.RAM.Loop .*Algorithms.Matrix.Scan"):
            check_boundaries({"Computation.Record.Fold": ["Computation.RAM.Loop"],
                              "Computation.RAM.Loop": ["Algorithms.Matrix.Scan"],
                              "Algorithms.Matrix.Scan": []})

    def test_unclassified_or_missing(self):
        for graph in [{"Computation.New.Reader": []}, {"Algorithms.New": []},
                      {"Algorithms.Graph.Check": ["Computation.RAM.Missing"]}]:
            with self.subTest(graph=graph), self.assertRaises(ValueError):
                check_boundaries(graph)
