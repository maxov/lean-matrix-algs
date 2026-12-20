import MatrixAlgorithms.VectorWork

/-! Electrical energy with supplied resistances. The edge flow may be
signed, and a zero resistance contributes zero without a reciprocal. -/
namespace GraphAlgorithms
open MatrixAlgorithms MatrixAlgorithms.Vector MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

def flowEnergy (a : PairInput) := ∑ i, a.x i * (a.y i)^2

def loss : Block :=
  .seq (.op (.alu .mul 10 ![9,9])) (.op (.alu .mul 8 ![8,10]))

theorem loss_spec : Binary loss (fun r v => r*v^2) 2 := by
  refine ⟨rfl,?_⟩
  intro w s r v hr hv
  have square := exec_mul (w := w) (dst := 10) hv hv
  have scale := exec_mul (s := s.set 10 (.inr (v*v))) (w := w) (a := 8) (b := 10)
    (dst := 8) (x := r) (y := v*v) hr rfl
  simp only [sq]
  refine ⟨_,square.seq scale,rfl,?_,fun _ _ => rfl⟩
  intro i h
  simp at h
  simp [Data.set,h]

theorem flowEnergy_time : Realizes (reducePair loss) (entry pairEnc) (slice 0 encReal)
    flowEnergy (fun a => 10*a.n+10) (Frame Set.univ {0}) :=
  reducePair_time loss_spec

theorem flowEnergy_work : RealComputableInO flowEnergy (· + 1) PairInput.n :=
  flowEnergy_time.work (k := 8) (c := 11) (by decide) (by decide) (by decide)
    (entry_init pairEnc PairInput.n) (fun _ => by omega)

private def check : PairInput := ⟨2,![0,3],![7,-2]⟩

example : ∃ t, ExecutesSlice (M := real) 8 ((reducePair loss).program 0)
    (.initList (.inl 0) (pairEnc.encode check)) [.inr 12] t ∧ t ≤ 31 := by
  have ok : entry pairEnc 8 check (initial (pairEnc.encode check)) := by
    refine ⟨le_rfl,⟨by decide,?_⟩,rfl⟩
    change ∀ v ∈ ([.inl 2,.inr 0,.inr 3,.inl 2,.inr 7,.inr (-2)] : Cells), admissible 8 v = true
    simp [admissible]
  have h := flowEnergy_time.executesSlice ok (by decide)
  have val : flowEnergy check = 12 := by
    change (∑ i : Fin 2, (![0,3] i : ℝ) * (![7,-2] i : ℝ)^2) = 12
    norm_num [Fin.sum_univ_two]
  rw [val,encField_encode] at h
  exact h

end
end GraphAlgorithms
