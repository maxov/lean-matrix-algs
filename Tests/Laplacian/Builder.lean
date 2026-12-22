import Algorithms.Laplacian.Factor.Storage.Certified

namespace GraphAlgorithms.Elim.Incidence.Machine.Checks
open MatrixAlgorithms MatrixAlgorithms.SparseFactor Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

theorem empty (G : Graph 0 0) (b : Vec 0) (p : ℕ) (u : Supply 1 0) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (volume 0 0 1) ≤ w) :
    let x := request G 0 (fun i => Fin.elim0 i) (by decide : 0 < 1) b p u
    ∃ j, ExecutesSlice (M := real) w (builder.program 7) (.initList (.inl 0) (enc.encode x))
      (resultEnc.encode ⟨0,⟨rfl,[],0⟩⟩) j ∧ j ≤ 123 := by
  let x := request G 0 (fun i => Fin.elim0 i) (by decide : 0 < 1) b p u
  obtain ⟨y,j,⟨F,rfl,ok⟩,run,le⟩ := execute x hw
  have len : F.ops.length ≤ 0 := ok.length
  have ops : F.ops = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
  have piv : F.pivot = 0 := funext fun i => Fin.elim0 i
  change ∃ j, ExecutesSlice (M := real) w (builder.program 7)
    (.initList (.inl 0) (enc.encode x)) (resultEnc.encode ⟨0,⟨rfl,[],0⟩⟩) j ∧ _
  refine ⟨j,?_,le⟩
  change ExecutesSlice (M := real) w _ _ (MatrixAlgorithms.Operator.cellsEnc.encode
    (cells F.ops F.pivot)) j at run
  rw [ops,piv] at run
  exact run

theorem three_vertices (G : Graph 3 2) (b : Vec 3) (p : ℕ) (B : Bins) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (volume 3 2 2) ≤ w) :
    ∃ steps : Supply 4 10 → ℕ,
      (∀ u, let x := request G 1 (fun _ => one_pos) (by decide : 0 < 2) b p u
        ∃ y, solution x y ∧ ExecutesSlice (M := real) w (builder.program 7)
          (.initList (.inl 0) (enc.encode x)) (resultEnc.encode y) (steps u)) ∧
      trial B G 1 (fun _ => one_pos) (by decide : 0 < 2)
        (fun u => (steps u : ℝ)) ≤ 27915 := by
  obtain ⟨steps,run,bound,_⟩ := measured B G 1 (fun _ => one_pos) (by decide : 0 < 2) b p hw
  refine ⟨steps,run,bound.trans ?_⟩
  have three : Nat.clog 2 3 = 2 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^1 < 3))
  have ten : Nat.clog 2 10 = 4 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^3 < 10))
  norm_num [expectedTime,fixed,initTime,Pool.Machine.fee,rate,three,ten]

end
end GraphAlgorithms.Elim.Incidence.Machine.Checks
