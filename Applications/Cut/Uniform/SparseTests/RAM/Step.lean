import Applications.Cut.Uniform.SparseTests.RAM.Scores

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

variable {a : Stream n m z} {K : ℝ} {med : Vec m} {x y : Vec n} {p q : ℕ}

def adjust : Block :=
  .seq (.op (.alu .mul 8 ![8,22])) <| .seq (.op (.alu .add 8 ![23,8])) (.op (.alu .mul 8 ![9,8]))

def changeStart : Block :=
  .seq (.op (.copy 5 20)) <| .seq (.op (.alu .mul 19 ![19,19])) <|
  .seq (.op (.const 23 (.rational 1))) (.op (.const 22 (.rational 1)))

def reweight : Block :=
  .seq changeStart <| .seq (checkedDiv 22 19 10) (update (.seq (pair 4) adjust))

theorem reweight_spec (h : Result y p s) (param : s.regs 19 = .inr K)
    (base : s.regs 20 = .inl q) (data : Holds s q x) (low : q+n ≤ p)
    (room : p+1+n < 2^w) :
    ∃ t, Exec w reweight s t (12*n+11) ∧
      slice 21 vectorEnc w (List.ofFn (Weights.step K x y)) t := by
  have start : ∃ d, Exec w changeStart s d 4 ∧ d.regs 5 = .inl q ∧
      d.regs 19 = .inr (K*K) ∧ d.regs 23 = .inr 1 ∧ d.regs 22 = .inr 1 :=
    ⟨_,thenDo 3 (exec_copy base (by omega)) <|
      thenDo 2 (exec_mul (x := K) (y := K) (by exact param) (by exact param))
        (exec_one.seq exec_one),rfl,rfl,rfl,rfl⟩
  obtain ⟨d,run,right,kk,one,num⟩ := start
  obtain ⟨e,div,inv,_,fr⟩ := checkedDiv_spec (flag := 10) w num kk (by decide) (by decide)
  rw [one_div] at inv
  have reg := (Frame.scratch run.within {5,19,23,22} (by decide)).union fr
  have head : Bounds e n := ⟨(reg.reg 1 (by decide)).trans h.one,(reg.reg 2 (by decide)).trans h.len⟩
  have addr := (reg.reg 4 (by decide)).trans h.out
  obtain ⟨t,pass,_,out,k,rest⟩ := zipWith_spec (lhs := 4) (op := adjust) (b := 3)
    (f := fun u v => v * (1 + u * (K*K)⁻¹)) (x := y) (y := x) rfl (by
      intro f u v keep hu hv
      have r := (keep 22 (by decide)).trans inv
      have l := (keep 23 (by decide)).trans ((fr.reg 23 (by decide)).trans one)
      refine ⟨_,thenDo 2 (exec_mul hu r) <|
        thenDo 1 (exec_add (x := 1) (y := u*(K*K)⁻¹) (by exact l) rfl)
          (exec_mul (x := v) (y := 1+u*(K*K)⁻¹) (by exact hv) rfl),rfl,?_,fun _ _ => rfl⟩
      intro i hi
      simp at hi
      simp [Data.set,hi.1])
    head addr ((fr.reg 5 (by decide)).trans right) addr (by decide) room.le
    (by omega : n < 2^w) room.le (by omega) (by omega) (by omega)
    (fun i => (reg.mem _ (by simp)).trans (h.data i))
    (fun i => (reg.mem _ (by simp)).trans (data i))
  rw [show 12*n+11 = 4+(4+(1+(n*(4+3+3+2)+2))) by omega]
  exact ⟨_,run.seq (div.seq pass),vector_result ((k 21 (by decide)).trans
    ((reg.reg 21 (by decide)).trans h.ret)) (by omega)
    ((rest _ (by omega)).trans ((reg.mem _ (by simp)).trans h.lenCell)) out⟩

def step : Block :=
  .seq sketch <| .seq stepStart <| .seq build <| .seq multiply reweight

def Stream.next (a : Stream n m z) (K : ℝ) (x : Vec n) (med : Vec m) :=
  Weights.step K x (a.tests.matrix *ᵥ (Pricing.sketch ∘ med))

theorem step_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn med) ++
      .inr K :: (vectorEnc.encode (List.ofFn x) ++ a.raw))) (wide : 8 ≤ w)
    (room : last (offset n m) n m z+1+n < 2^w) :
    ∃ t, Exec w step s t (20*n+10*m+48*z+63) ∧
      slice 21 vectorEnc w (List.ofFn (a.next K x med)) t := by
  obtain ⟨v,tail⟩ := MatrixAlgorithms.split input
  rw [vector_length,zero_add,outputsSlice_cons] at tail
  obtain ⟨vec,raw⟩ := MatrixAlgorithms.split tail.2
  rw [vector_length,show m+1+1+(n+1) = offset n m by unfold offset weightPtr; omega] at raw
  obtain ⟨len,hx⟩ := vector_slice.mp vec
  have fit := room
  unfold last dest cols rows offset weightPtr at fit
  obtain ⟨d,sk,h,ptr,vals,old⟩ := sketch_spec zero v wide (by omega)
  obtain ⟨e,start,one,base,param,wt,mem⟩ := stepStart_spec h ((old _ le_rfl).trans tail.1)
    ((old _ (by omega)).trans len) (by unfold offset weightPtr; omega : offset n m < 2^w)
  have input' : OutputsSlice e.mem (offset n m) a.raw :=
    fun i hi => (congrFun mem _).trans ((old _ (by unfold offset weightPtr; omega)).trans (raw i hi))
  obtain ⟨f,pre,hf,mat,rest⟩ := build_spec one base input'
    (by omega : last (offset n m) n m z < 2^w)
  have vptr := (Frame.saved pre.within 18 (by decide)).trans
    ((Frame.saved start.within 18 (by decide)).trans ptr)
  obtain ⟨g,mul,res,low⟩ := multiply_spec (x := Pricing.sketch ∘ med) hf.toBounds
    hf.row hf.col hf.value vptr hf.tests mat
    (fun i => (rest _ (by unfold dest cols rows offset weightPtr; omega)).trans
      ((congrFun mem _).trans (vals i))) (by unfold dest cols; omega) (by unfold dest; omega)
    (by unfold dest cols rows offset weightPtr; omega) room
  have param' := (Frame.saved mul.within 19 (by decide)).trans
    ((Frame.saved pre.within 19 (by decide)).trans param)
  have wt' := (Frame.saved mul.within 20 (by decide)).trans
    ((Frame.saved pre.within 20 (by decide)).trans wt)
  have sep : weightPtr m+n < dest (offset n m) m z := by unfold dest cols rows offset; omega
  obtain ⟨t,lastRun,out⟩ := reweight_spec (x := x) res param' wt'
    (fun i => (low _ (by omega)).trans ((rest _ (by omega)).trans ((congrFun mem _).trans
      ((old _ (by unfold weightPtr; omega)).trans (hx i))))) (by omega) room
  rw [show 20*n+10*m+48*z+63 =
      10*m+9+(6+(4*n+32*z+24+(4*n+16*z+13+(12*n+11)))) by omega]
  exact ⟨_,sk.seq (start.seq (pre.seq (mul.seq lastRun))),out⟩

end
end UniformCut.SparseTests.RAM
