import Algorithms.Laplacian.Factor.LowDegree.Build
import Algorithms.Laplacian.Execution.Setup.Install

/-! Read the original factor tolerance and account for the extra split
work in the prelude. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
open Setup
variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

/-- Double the reciprocal before rounding it to a word. -/
def setupCode : Block := .seq parse (.seq (.op (.alu .add 8 ![8,8]))
  (.seq parameters (.seq (.seq splitCode digitCode) Setup.write)))

theorem setup_spec (hn : 1 < n) (he : 0 < η) (ep : 0 < ε)
    (room : Room n m w δ (η/2) ε) (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (raw G b δ η ε)) :
    ∃ t, ExecWithin w setupCode s t (prefixTime n m δ (η/2) ε) ∧ t.regs 0 = .inl 0 ∧
      t.regs 22 = .inl (bits n m δ (η/2)) ∧
      OutputsSlice t.mem 0 (input G b (precision ε) (Setup.copies n δ (η/2))
        (2^bits n m δ (η/2))) := by
  obtain ⟨u,start,h,v,front,pad⟩ := parse_fits (w := w) zero data he ep room.base
  let d := u.set 8 (.inr (η⁻¹+η⁻¹))
  have add : Exec (M := real) w (.op (.alu .add 8 ![8,8])) u d 1 := exec_add v.factor v.factor
  have hd : Setup.Header n m d := ⟨h.zero,h.one,h.edges,h.vertices,h.ptr,h.next,h.last⟩
  have vd : Values δ (η/2) ε d := by
    refine ⟨v.exp,?_,v.solve,v.unit⟩
    rw [inv_div,div_eq_mul_inv,two_mul]; rfl
  obtain ⟨y,count,hy,c,my⟩ := parameters_spec hd vd room
  obtain ⟨z,set,r,mz⟩ := compute_spec hy c room hn (half_pos he)
  obtain ⟨t,save,out⟩ := Setup.write_spec (G := G) (b := b) room hn r
    (by rw [mz,my]; exact front) (by rw [mz,my]; exact pad)
  refine ⟨_,(start.seq (add.seq (count.seq (set.seq save)))).within.mono ?_,out⟩
  unfold prefixTime digitTime paramTime
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
