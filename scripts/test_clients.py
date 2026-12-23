"""Synthetic reference graphs for the client checks."""
import unittest

from check_clients import check_examples, consumers, owners


class ClientTests(unittest.TestCase):
    def test_helper_reaches_code_but_unrelated_declaration_does_not(self):
        modules = {"call": "Algorithms.Client", "helper": "Computation.Adapter",
                   "other": "Computation.Adapter", "step": "Computation.Step",
                   "unused": "Computation.Other"}
        edges = {("helper", "call"), ("step", "helper"), ("unused", "other")}
        self.assertEqual(consumers(modules, edges, ("Algorithms.",)), {"Computation.Adapter", "Computation.Step"})

    def test_generated_equation_does_not_create_a_false_client(self):
        declarations = {"bit": ("Computation.Tape", "def"), "bit.eq_1": ("Computation.Law", "theorem")}
        self.assertEqual(owners(declarations)["bit.eq_1"], "Computation.Tape")

    def test_checks_body_and_helpers(self):
        modules = {"proof": "Examples.Client", "helper": "Examples.Client",
                   "spec": "Algorithms.Public", "raw": "Computation.Memory.Frame"}
        uses = {("spec", "proof"): {"body"}, ("helper", "proof"): {"body"}}
        need = {"Examples.Client": {"spec"}}
        check_examples(modules, uses, need)
        with self.assertRaisesRegex(ValueError, "uses raw"):
            check_examples(modules, uses | {("raw", "helper"): {"type"}}, need)
        with self.assertRaisesRegex(ValueError, "no longer exercises"):
            check_examples(modules, {("spec", "proof"): {"type"}}, need)
