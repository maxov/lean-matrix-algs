import GraphAlgorithms.Banked.IncidenceMeasured

namespace GraphAlgorithms.Elim.Incidence.Checks
open RealRAM
noncomputable section

def light : Edge 3 := ⟨1,2,1,one_pos⟩
def heavy : Edge 3 := ⟨2,1,3,by norm_num⟩
def history : Bag 3 := [light,⟨1,0,2,by norm_num⟩,⟨1,1,2,by norm_num⟩,heavy]

/-- Ignore a loop and skip one stale neighbor, retaining both directions
of a parallel edge in insertion order. All three non-loop cells are charged. -/
theorem stale :
    Hoare readRow (Ready {0} history 1) (Buffer 1 [light,heavy]) 133 :=
  read_spec (D := {0}) (H := history) (k := 1) (by decide)

theorem empty (G : Graph 0 0) (b : Vec 0) (p : ℕ) (w : Supply 1 0) :
    Hoare builder (Source G 0 b p 1 w)
      (fun s => s.nat 0 0 = 0 ∧ s.nat 0 3 = 0 ∧ s.nat 0 2 = p) 44 := by
  intro s h
  obtain ⟨_,inp,prec,out,c⟩ := builder_spec (fun i => Fin.elim0 i) (by decide) h
  obtain ⟨l,tab,len,_⟩ := out.ops
  have z : l.length = 0 := Nat.eq_zero_of_le_zero len
  exact ⟨⟨inp.graph.vertices,tab.count.trans z,prec⟩,c⟩

/-- Three vertices, two edges, two copies of each original or shift edge.
The expectation is on the steps of the actual composed command. -/
theorem three_vertices (G : Graph 3 2) (b : Vec 3) (p : ℕ) (B : Bins) :
    trial B G 1 (fun _ => one_pos) (by decide : 0 < 2) (fun w =>
      ((RealRAM.run builder emptyEnv (encode G 1 b p 2 w)).usage.steps : ℝ)) ≤ 37195 := by
  apply (measured_steps B G 1 (fun _ => one_pos) (by decide : 0 < 2)
    (encode G 1 b p 2) (encode_spec G 1 b p 2)).trans
  have three : Nat.clog 2 3 = 2 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^1 < 3))
  have ten : Nat.clog 2 10 = 4 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^3 < 10))
  norm_num [expectedTime,fixed,initTime,poolFee,rate,three,ten]

end
end GraphAlgorithms.Elim.Incidence.Checks
