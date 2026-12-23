import Applications.Cut.Uniform.Solver.Assembly.Run

/-! Save the price pointer and test index across rate assembly. The
test count, coordinate pointer and incumbent value survive in place. -/
noncomputable section
namespace UniformCut.RAM.Assembly
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m q k w p r c v u j : ℕ} {s : D} {T : Type}
    {b : Numerical.Board n m (Fin q) (Fin k)}
    {state : PricedState.State n m (Fin q) T}

def preserve (n m r c u p : ℕ) : Block :=
  .seq (.op (.copy 20 3)) <| .seq (.op (.copy 21 8)) <|
    .seq (assemble n m r c u p) (.seq (.op (.copy 3 20)) (.op (.copy 8 21)))

structure Preserved (s t : D) (p : ℕ) : Prop where
  price : t.regs 3 = s.regs 3
  index : t.regs 8 = s.regs 8
  tests : t.regs 17 = s.regs 17
  coord : t.regs 18 = s.regs 18
  score : t.regs 19 = s.regs 19
  low : ∀ i, i < p → t.mem i = s.mem i

theorem preserve_spec (rows : Indices s r b.G.src) (cols : Indices s c b.G.dst)
    (clip : Holds s u (Numerical.clipped b))
    (ptr : s.regs 3 = .inl v) (prices : Holds s (v+1) (b.prices state))
    (score : s.regs 19 = .inr (Sides.value (List.finRange n) (List.finRange m)
      (Numerical.clipped b) b.G.src b.G.dst state.X))
    (idx : s.regs 8 = .inl j) (fit : j < 2^w)
    (hr : r+m ≤ p) (hc : c+m ≤ p) (hv : v+1+m ≤ p) (hu : u+m ≤ p)
    (room : p+m+m+n < 2^w) :
    ∃ t, ExecWithin w (preserve n m r c u p) s t (time n m+4) ∧
      Output b state p t ∧ Preserved s t p := by
  have small : v < 2^w := by omega
  let a := s.set 20 (.inl v)
  let d := a.set 21 (.inl j)
  obtain ⟨e,go,out,keep⟩ := assemble_spec (s := d) (b := b) (state := state)
    (r := r) (c := c) (u := u) (v := v) rows cols clip ptr prices score hr hc hv hu room
  have vp : e.regs 20 = .inl v := Frame.saved go 20 (by rfl)
  have jp : (e.set 3 (.inl v)).regs 21 = .inl j := Frame.saved go 21 (by rfl)
  have run := (exec_copy (dst := 20) ptr small).within.seq
    ((exec_copy (s := a) (dst := 21) (a := 8) idx fit).within.seq
      (go.seq ((exec_copy (dst := 3) vp small).seq (exec_copy (dst := 8) jp fit)).within))
  exact ⟨_,run.mono (by omega),⟨out.scaled,out.weights,out.degree⟩,
    ptr.symm,idx.symm,Frame.saved go 17 (by rfl),Frame.saved go 18 (by rfl),
    Frame.saved go 19 (by rfl),fun i hi => keep i (.inl hi)⟩

end UniformCut.RAM.Assembly
