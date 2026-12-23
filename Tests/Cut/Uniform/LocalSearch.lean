import Applications.Cut.Uniform.LocalSearch.Work

open GraphAlgorithms GraphAlgorithms.Cut UniformCut.RAM.Improve

example (a : Instance) : Valid (result a.graph a.side) :=
  (correct a.graph a.valid).1

example (a : Instance) : Search.budget a.graph a.side + 1 ≤ Search.worst a.n a.m :=
  Search.bound a.graph a.side
