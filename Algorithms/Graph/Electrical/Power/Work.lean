import Algorithms.Graph.Electrical.Power.Output

/-! A fixed program on a graph, starting vector and iteration cap.
A successful path pays for just the solves up to and including the hit. -/
namespace GraphAlgorithms.Electrical.Power
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m w p j k : ℕ} {s t : D} {G : Graph n m} {x y : Vec n}

abbrev inputEnc : ValueEncoding real (Request × ℕ) := encProd LapMatrix.enc encWord

def result (a : Request × ℕ) :=
  let r := count a.1.G a.1.x a.2
  (List.ofFn (iter a.1.G a.1.x r),flag a.1.G a.1.x a.2,r)

def program : Block := .seq prepare (.seq loop finish)

def time (n m r : ℕ) := 48*n^3+27*n^2+47*n+62*m+105+r*(14*n^2+29*n+71)

def size (a : Request × ℕ) := a.1.n^3+a.1.m+a.2*(a.1.n^2+1)+1

theorem program_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (inputEnc.encode (⟨n,m,G,x⟩,k)))
    (fit : k < 2^w) (space : dense.extent n m < 2^w) :
    ∃ t, ExecWithin w program s t (time n m (count G x k)) ∧
      slice 14 outputEnc w (result (⟨n,m,G,x⟩,k)) t := by
  obtain ⟨data,num⟩ := MatrixAlgorithms.split (l := LapMatrix.enc.encode ⟨n,m,G,x⟩)
    (r := [.inl k]) input
  rw [LapMatrix.length,zero_add,outputsSlice_cons] at num
  obtain ⟨d,start,h⟩ := prepare_spec zero data num.1 fit space
  obtain ⟨e,run,l,done⟩ := loop_spec h space fit
  have room : LapMatrix.stop n m+1 < 2^w := by
    change mass (Direct.ret n m) n m+1+n*n < 2^w at space
    unfold mass flow Direct.ret at space
    omega
  have bit : flag G x k < 2^w := by
    unfold flag; split <;> omega
  obtain ⟨t,last,out⟩ := finish_spec done bit ((count_spec G x k).1.trans_lt fit) room
  exact ⟨_,(start.seq (run.seq last.within)).mono (by rw [dense_setup_cost]; unfold time cost; exact le_of_eq (by ring)),out⟩

theorem ready (a : Request × ℕ) (hw : Cslib.WordRAM.logWidth 10 (size a) ≤ w) :
    10 ≤ w ∧ a.2 < 2^w ∧ dense.extent a.1.n a.1.m < 2^w := by
  have small : Cslib.WordRAM.logWidth 8 (size a) ≤ w :=
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ 10)).trans hw
  have room := (space_of_width small).2
  have terms := Elimination.cubic_terms a.1.n
  have positive : a.2 ≤ a.2*(a.1.n^2+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold size at room
  refine ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw,by omega,?_⟩
  change mass (Direct.ret a.1.n a.1.m) a.1.n a.1.m+1+a.1.n*a.1.n < 2^w
  unfold mass flow Direct.ret LapMatrix.stop COO.width COO.height COO.weights COO.columns
  rw [← sq]
  omega

def budget (a : Request × ℕ) := time a.1.n a.1.m (count a.1.G a.1.x a.2)

theorem path : Realizes program
    (fun w a s => s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (inputEnc.encode a) ∧
      a.2 < 2^w ∧ dense.extent a.1.n a.1.m < 2^w)
    (slice 14 outputEnc) result budget (fun _ t => ∃ p, t.regs 14 = .inl p) := by
  rintro w ⟨⟨n,m,G,x⟩,k⟩ s ⟨zero,data,fit,room⟩
  obtain ⟨_,run,out⟩ := program_spec (G := G) (x := x) (k := k) zero data fit room
  exact ⟨_,run,out,_,out.choose_spec.1⟩

theorem execute (a : Request × ℕ) (hw : Cslib.WordRAM.logWidth 10 (size a) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (program.program 14)
      (.initList (.inl 0) (inputEnc.encode a)) (outputEnc.encode (result a)) j ∧
        j ≤ budget a + 1 :=
  path.executesSlice (a := a) ⟨rfl,initial_slice _,(ready a hw).2⟩
    ((by decide : program.size < 2^10).trans_le
      (Nat.pow_le_pow_right (by decide) (ready a hw).1))

theorem work : UniformComputableInOLogWord inputEnc outputEnc result size id := by
  apply path.work (k := 10) (c := 136) (by decide) (by decide) (by decide)
  · exact fun a w hw _ => ⟨rfl,initial_slice _,(ready a hw).2⟩
  intro a
  have terms := Elimination.cubic_terms a.1.n
  have sq : a.1.n ≤ a.1.n^2 := by nlinarith
  have le := Nat.mul_le_mul (count_spec a.1.G a.1.x a.2).1
    (show 14*a.1.n^2+29*a.1.n+71 ≤ 136*(a.1.n^2+1) by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm a.2 (136:ℕ),Nat.mul_assoc] at le
  unfold budget time size id
  omega

end
end GraphAlgorithms.Electrical.Power
