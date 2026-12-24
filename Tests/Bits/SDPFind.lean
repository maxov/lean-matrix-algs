import Algorithms.Solvers.SDP.Binary.Maximize

/-! Check that the binary SDP entry points compose with computed bounds
and pay for initialization even with no variables and no constraints. -/
namespace SDPSearchTests
open MatrixAlgorithms MatrixAlgorithms.SDP MatrixAlgorithms.SDP.Binary Turing.MultiTapeTM

example : ComputableInPolyTime
    (fun L : Input => (System.find L.2 1 (1/2)).map List.ofFn)
    enc (encSilentOption (encList encRat)) :=
  find_polyTime (α := Input) (e := enc) (d := fun x => x.1) (L := fun x => x.2)
    (B := fun _ => 1) (r := fun _ => 1/2) dim_polyTime blocks_polyTime (.const 1) (.const (1/2))

example : Ellipsoid.Binary.OraclePolyTime (d := fun L : Input => L.1)
    (fun L c => System.maximize L.2 c 1 ((1/2) / System.weight L.2) (1/32)) enc :=
  maximize_oracle_polyTime (α := Input) (e := enc) (d := fun x => x.1) (L := fun x => x.2)
    (B := fun _ => 1) (ρ := fun x => (1/2) / System.weight x.2) (ε := fun _ => 1/32)
    dim_polyTime blocks_polyTime (.const 1)
    (ComputableInPolyTime.rat_div' (.const (1/2)) (weight_polyTime
      (α := Input) (d := fun x => x.1) (L := fun x => x.2) blocks_polyTime)) (.const (1/32))

example : (System.find ([] : System 0) 1 (1/2)).map List.ofFn = some [] := rfl
example : (System.maximize ([] : System 0) 0 1 1 (1/32)).map List.ofFn = some [] := rfl

end SDPSearchTests
