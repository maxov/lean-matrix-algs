import Algorithms.Laplacian.Schur.Machine.Call

namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w p q r c v : ℕ} {s t : D} {A : Mat n} {k i : Fin n} {l : List (Edit n)}

open LapMatrix

def solveFactor : Block := .seq setup call

def cost (n m : ℕ) := 24*n^3+75*n^2+63*n+62*m+116

theorem setup_price (n m z : ℕ) :
    setupTime n m z = 24*n^3+27*n^2+43*n+14*z+62*m+79 := by
  simp [setupTime,assembleTime,price,LapMatrix.cost,fillTime,factorTime,time,stageTime,packFactorTime]
  ring

theorem setup_bound (n m z : ℕ) (cap : z ≤ n*n) :
    setupTime n m z + queryTime n z ≤ cost n m := by
  rw [setup_price]
  rw [← sq] at cap
  unfold cost queryTime
  omega

def input : Rep real 24 System := fun w a s => s.regs 0 = .inl 0 ∧
  OutputsSlice s.mem 0 (sysEnc.encode a) ∧ endAt a.n a.m+1+a.n < 2^w

variable {a : System}

theorem program_spec (net : Network a.A) (h : input w a s) :
    ∃ t, ExecWithin w solveFactor s t (cost a.n a.m) ∧
      slice 16 vectorEnc w (List.ofFn (correct (packed net) a.b)) t ∧
      Prepared (storedAt a.n a.m) (packed net) t ∧ OutputsSlice t.mem 0 (sysEnc.encode a) := by
  obtain ⟨zero,data,room⟩ := h
  obtain ⟨d,start,ok,ptr,src,_⟩ := setup_spec net zero data (by omega : endAt a.n a.m < 2^w)
  let u := resultPtr (storedAt a.n a.m) (packed net)
  have cap := packed_length net
  have shape : u = storedAt a.n a.m+(3*(packed net).ops.length+a.n+4) := by
    unfold u resultPtr; rw [cells_length]
  have low : base a.n a.m ≤ u := by rw [shape]; unfold storedAt finish column tmp; omega
  have high : u ≤ endAt a.n a.m := by
    rw [shape]; unfold endAt limit vals cols rows storedAt; omega
  obtain ⟨t,run,prepared,_,ans,frame⟩ := call_spec ok ptr (system_slices src).2 low
    (by omega : u+1+a.n < 2^w)
  refine ⟨_,(start.seq run).mono (setup_bound _ _ _ cap),ans,prepared,keepSlice src ?_⟩
  intro i hi
  rw [input_length] at hi
  exact frame _ (.inl (by change 0+i < u; omega))

theorem init (hw : Cslib.WordRAM.logWidth 9 a.size ≤ w) :
    input w a (initial (sysEnc.encode a)) := by
  refine ⟨rfl,initial_slice _,?_⟩
  have hw8 : Cslib.WordRAM.logWidth 8 a.size ≤ w :=
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9)).trans hw
  have room := (space_of_width hw8).2
  have terms := Elimination.cubic_terms a.n
  unfold System.size at room
  simp only [endAt,limit,vals,cols,rows,finish,column,tmp,base,start,rhs,Bool.false_eq_true,
    ↓reduceIte,stop,COO.width,COO.height,COO.weights,COO.columns,← sq]
  omega

theorem code_size : solveFactor.size < 2^9 := by decide

theorem execute (net : Network a.A) (hw : Cslib.WordRAM.logWidth 9 a.size ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (solveFactor.program 16)
      (.initList (.inl 0) (sysEnc.encode a))
      (vectorEnc.encode (List.ofFn (correct (packed net) a.b))) j ∧ j ≤ cost a.n a.m+1 := by
  obtain ⟨_,⟨_,le,run⟩,ans,_⟩ := program_spec net (init hw)
  exact ⟨_,ans.halt run (code_size.trans_le
    (Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_right 9 (Nat.succ_pos _)).trans hw))),Nat.add_le_add_right le 1⟩

theorem work {valid : System → Prop} {R : System → List ℝ → Prop}
    (spec : ∀ a, valid a → ∃ h : Network a.A, R a (List.ofFn (correct (packed h) a.b))) :
    UniformSearchComputableInOLogWord sysEnc vectorEnc valid R System.size (· + 1) := by
  have solves : Solves solveFactor input (slice 16 vectorEnc) valid R (fun a => cost a.n a.m)
      (fun s t => ∃ a : System, OutputsSlice s.mem 0 (sysEnc.encode a) ∧
        OutputsSlice t.mem 0 (sysEnc.encode a)) := by
    intro a ha
    obtain ⟨h,ok⟩ := spec a ha
    refine ⟨_,ok,?_⟩
    intro w s hs
    obtain ⟨t,run,out,_,same⟩ := program_spec h hs
    exact ⟨_,run,out,a,hs.2.1,same⟩
  apply solves.work (k := 9) (c := 162) (by decide) code_size (by decide) (fun _ _ _ hw _ => init hw)
  intro a _
  have := Elimination.cubic_terms a.n
  unfold cost System.size
  omega

/-- Includes arbitrary nonnegative shifts and consistent singular systems. -/
theorem solve_work : UniformSearchComputableInOLogWord sysEnc vectorEnc
    (fun a => Network a.A ∧ ∃ x, a.A *ᵥ x = a.b)
    (fun a l => ∃ y, l = List.ofFn y ∧ a.A *ᵥ y = a.b) System.size (· + 1) :=
  work fun _ h => ⟨h.1,_,rfl,packed_consistent _ h.2⟩

end
end GraphAlgorithms.Schur.Machine
