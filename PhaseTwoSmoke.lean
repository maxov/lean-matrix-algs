import RealRAM.PhaseTwo
/-! Executable smoke tests for emitted control flow. This runner uses
lists for the three stacks. The resource proofs use Wire.Steps and do
not depend on the runner or its observation fuel. -/
open RealRAM.Wire

private def drive : Nat → List Native → Stacks → Option Word
  | _,[],⟨d,[],[]⟩ => some d
  | 0,_,_ | _,[],_ => none
  | n+1,p::ps,s =>
    let next := fun q u => drive n q u
    match p with
    | .nop => next ps s
    | .seq q v => next (q::v::ps) s
    | .drain =>
      match s.l, s.r with
      | b::l,r => next (p::ps) ⟨b::s.data,l,r⟩
      | [],b::r => next (p::ps) ⟨b::s.data,[],r⟩
      | [],[] => next ps s
    | .write b => next ps {s with data := b::s.data}
    | .branch q v =>
      match s.data with
      | b::d => next ((if b then q else v)::ps) {s with data := d}
      | [] => none
    | .read m =>
      match s.data with
      | b::d => next ps (route m [b] {s with data := d})
      | [] => none
    | .loop m q =>
      match s.data with
      | b::d => next (if b then q::p::ps else ps) (route m [b] {s with data := d})
      | [] => none

private def check (p : Native) (input output : Word) :=
  match drive 10000000 [p] ⟨input,[],[]⟩ with
  | none => false
  | some w => w == output

def main : IO Unit := do
  unless check (compile division) (encode fractions)
      (encode (saveN (saveQ fractions 2 0 ((14,0),14)) 0 0 1)) do
    throw <| IO.userError "Division or comparison failed"
  let dot := native genericDot.proc.code
  unless check dot (encode (dotInput (n := 0) 0 0)) (encode (integer 0)) do
    throw <| IO.userError "Empty dot product failed"
  unless check dot (encode (dotInput (n := 2) ![2,-2] ![-3,-3]))
      (encode (((6,6),0) : Q)) do
    throw <| IO.userError "Signed cancellation failed"
  IO.println "All three compiled tape programs passed."
