import Applications.Cut.Uniform.SparseTests.RAM.Product

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

variable {a : Stream n m z} {p : ℕ}

def mix (x : Vec m) : Vec m := fun i => ((m : ℝ)⁻¹+x i)/2

def average : Block :=
  .seq (.seq (.op (.const 19 (.rational 1))) <| .seq (.op (.alu .add 20 ![19,19]))
    (.op (.alu .toField 18 ![2]))) <| .seq (checkedDiv 19 18 10)
    (update (.seq (loadAt 8 10 4 3) <| .seq (.op (.alu .add 8 ![19,8]))
      (.op (.alu .div 8 ![8,20]))))

theorem average_spec {x : Vec m} (h : Result x p s) (room : p+1+m < 2^w) :
    ∃ t, Exec w average s t (9*m+10) ∧ slice 21 vectorEnc w (List.ofFn (mix x)) t := by
  have prep : ∃ t, Exec (M := real) (r := 24) w (.seq (.op (.const 19 (.rational 1))) <|
      .seq (.op (.alu .add 20 ![19,19])) (.op (.alu .toField 18 ![2]))) s t 3 ∧
      t.regs 19 = .inr 1 ∧ t.regs 20 = .inr 2 ∧ t.regs 18 = .inr (m : ℝ) := by
    refine ⟨_,exec_one.seq ((exec_add (x := 1) (y := 1) rfl rfl).seq
      (exec_toField (i := m) (by exact h.len) (by omega))),rfl,?_,rfl⟩
    simp [Data.set,one_add_one_eq_two]
  obtain ⟨d,init,one,two,den⟩ := prep
  obtain ⟨e,div,inv,_,fr⟩ := checkedDiv_spec (flag := 10) w one den (by decide) (by decide)
  have regs := (Frame.scratch init.within {18,19,20} (by decide)).union fr
  have hd : Bounds e m := ⟨(regs.reg 1 (by decide)).trans h.one,(regs.reg 2 (by decide)).trans h.len⟩
  obtain ⟨t,run,_,out,k,mem⟩ := update_spec (b := 4) (v := mix x)
    (element := .seq (loadAt 8 10 4 3) <| .seq (.op (.alu .add 8 ![19,8])) (.op (.alu .div 8 ![8,20])))
    hd ((regs.reg 4 (by decide)).trans h.out) (by omega : m < 2^w) room.le rfl (by
      intro j f hf
      have ld := exec_loadFieldAt (dst := 8) (tmp := 10)
        ((hf.keep 4 (by decide)).trans ((regs.reg 4 (by decide)).trans h.out)) hf.idx
        (by omega : p+1+j.val < 2^w)
        ((hf.rest _ (by omega)).trans ((regs.mem _ (by simp)).trans (h.data j)))
      rw [one_div] at inv
      refine ⟨_,ld.seq ((exec_add (x := (m : ℝ)⁻¹) (y := x j)
        (by exact (hf.keep 19 (by decide)).trans inv) rfl).seq
        (exec_div (x := (m : ℝ)⁻¹+x j) (y := 2) rfl
          (by exact (hf.keep 20 (by decide)).trans ((fr.reg 20 (by decide)).trans two))
          two_ne_zero)),rfl,hf.idx,?_,rfl⟩
      intro l hl
      obtain ⟨_,a,_,b,_⟩ := protected_ne hl
      simp [Data.set,a,b])
  rw [show 9*m+10 = 3+(4+(1+(m*(4+3+2)+2))) by omega]
  exact ⟨_,init.seq (div.seq run),vector_result ((k 21 (by decide)).trans
    ((regs.reg 21 (by decide)).trans h.ret)) (by omega)
    ((mem _ (by omega)).trans ((regs.mem _ (by simp)).trans h.lenCell)) out⟩

def transpose : Block :=
  .seq (.op (.copy 8 5)) <| .seq (.op (.copy 5 7)) <| .seq (.op (.copy 7 8))
    (.op (.copy 14 15))

def priceStart : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 17 0)) <|
  .seq (.op (.alu .wordAdd 17 ![17,1])) (.op (.copy 18 1))

def price : Block :=
  .seq priceStart <| .seq build <| .seq transpose <| .seq multiply average

def Stream.price (a : Stream n m z) (x : Vec n) := mix (a.tests.swap.matrix *ᵥ x)

theorem price_spec {x : Vec n} (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn x) ++ a.raw))
    (room : last (n+1) n m z+1+m < 2^w) :
    ∃ t, Exec w price s t (4*n+13*m+48*z+55) ∧
      slice 21 vectorEnc w (List.ofFn (a.price x)) t := by
  obtain ⟨vec,raw⟩ := MatrixAlgorithms.split input
  rw [vector_length,zero_add] at raw
  obtain ⟨len,hx⟩ := vector_slice.mp vec
  have room' := room
  unfold last dest cols rows at room'
  have start : ∃ t, Exec w priceStart s t 4 ∧ t.regs 1 = .inl 1 ∧
      t.regs 17 = .inl (n+1) ∧ t.regs 18 = .inl 1 ∧ t.mem = s.mem :=
    ⟨_,thenDo 3 (exec_word (by omega)) <|
      thenDo 2 (exec_read (a := 0) (by exact zero) len (by omega) (decide_eq_true (by omega : n < 2^w))) <|
      thenDo 1 (exec_wordAdd (u := n) (v := 1) rfl rfl (by omega))
        (exec_copy (n := 1) rfl (by omega)),rfl,rfl,rfl,rfl⟩
  obtain ⟨d,r,one,base,ptr,mem⟩ := start
  rw [← mem] at raw
  obtain ⟨e,pre,h,mat,rest⟩ := build_spec one base raw (by omega : last (n+1) n m z < 2^w)
  have swap : ∃ t, Exec w transpose e t 4 ∧ t.regs 7 = .inl (cols (n+1) m z) ∧
      t.regs 5 = .inl (rows (n+1) m) ∧ t.regs 14 = .inl m := by
    have fr : rows (n+1) m < 2^w := by unfold rows; omega
    have fc : cols (n+1) m z < 2^w := by unfold cols rows; omega
    exact ⟨_,thenDo 3 (exec_copy h.col fc) <| thenDo 2 (exec_copy (by exact h.row) fr) <|
      thenDo 1 (exec_copy rfl fc) (exec_copy (n := m) (by exact h.edges) (by omega)),rfl,rfl,rfl⟩
  obtain ⟨f,sw,row,col,height⟩ := swap
  have frame := Frame.scratch sw.within {8,5,7,14} (by decide)
  have data : COO.Arrays f (cols (n+1) m z) (rows (n+1) m) (dest (n+1) m z+n) a.tests.swap :=
    ⟨fun i => (congrFun frame.mem_eq _).trans (mat.col i),
      fun i => (congrFun frame.mem_eq _).trans (mat.row i),
      fun i => (congrFun frame.mem_eq _).trans (mat.weight i)⟩
  have same := (frame.reg 18 (by decide)).trans (Frame.saved pre.within 18 (by decide))
  obtain ⟨g,run,res,_⟩ := multiply_spec (x := x)
    ⟨(frame.reg 1 (by decide)).trans h.one,(frame.reg 2 (by decide)).trans h.len⟩ row col
    ((frame.reg 6 (by decide)).trans h.value)
    (same.trans ptr) height data
    (fun i => (congrFun frame.mem_eq _).trans ((rest _ (by unfold dest cols rows; omega)).trans
      ((congrFun mem _).trans (hx i)))) (by unfold dest; omega) (by unfold dest cols; omega)
    (by unfold dest cols rows; omega) room
  obtain ⟨t,avg,out⟩ := average_spec res room
  rw [show 4*n+13*m+48*z+55 = 4+(4*n+32*z+24+(4+(4*m+16*z+13+(9*m+10)))) by omega]
  exact ⟨_,r.seq (pre.seq (sw.seq (run.seq avg))),out⟩

end
end UniformCut.SparseTests.RAM
