import Applications.Cut.Uniform.SparseTests.RAM.Stream

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

variable {a : Stream n m z}

def ratio : Block :=
  .seq fetch <| .seq (loadAt 11 10 16 9) <| .seq (checkedDiv 8 11 10)
    (.branch (belowLength 9 15) (.op (.const 8 (.rational 1))) .skip)

theorem ratio_spec (h : Ready a o w s) (cap : Holds s (dest o m z) a.cap)
    (i : Fin z) (idx : s.regs 3 = .inl i.val) :
    ∃ t, Exec w ratio s t 14 ∧ t.regs 8 = .inr (a.tests.value i) := by
  obtain ⟨d,r,row,num⟩ := fetch_spec h i idx
  have frame := Frame.scratch r.within {8,9,10} (by decide)
  have fit := h.fit
  have ld := exec_loadFieldAt (dst := 11) (tmp := 10)
    ((frame.reg 16 (by decide)).trans h.addr) row (by omega : dest o m z+(a.row i).val < 2^w)
    ((congrFun frame.mem_eq _).trans (cap (a.row i)))
  let e := (d.set 10 (.inl (dest o m z+(a.row i).val))).set 11 (.inr (a.cap (a.row i)))
  obtain ⟨f,div,val,_,fr⟩ := checkedDiv_spec (s := e) (a := 8) (b := 11) (flag := 10)
    (x := a.u (a.col i)) (y := a.cap (a.row i)) w num rfl (by decide) (by decide)
  have test := wordLt_eval (by omega : (a.row i).val < 2^w)
    (by unfold dest cols rows at fit; omega : m < 2^w) ((fr.reg 9 (by decide)).trans row)
    ((fr.reg 15 (by decide)).trans ((frame.reg 15 (by decide)).trans h.edges))
  by_cases lt : (a.row i).val < m
  · exact ⟨_,r.seq (ld.seq (div.seq (.branch_pos (n := 1)
      (test.trans (by simp [lt])) exec_one))),by simp [Data.set,Stream.tests,lt]⟩
  · exact ⟨_,r.seq (ld.seq (div.seq (.branch_neg (n := 0)
      (test.trans (by simp [lt])) .skip))),by simpa [Stream.tests,lt] using val⟩

def prepare : Block :=
  .seq (zeroScatter fetch) <| .seq (.op (.copy 4 6)) (update ratio)

theorem prepare_spec (h : Ready a o w s) (cur : s.regs 13 = .inl (dest o m z))
    (out : s.regs 4 = .inl (dest o m z)) :
    ∃ t, Exec w prepare s t (4*n+32*z+11) ∧ Ready a o w t ∧
      COO.Arrays t (rows o m) (cols o m z) (dest o m z+n) a.tests ∧
      (∀ j, j < dest o m z → t.mem j = s.mem j) := by
  obtain ⟨d,run,cap,hd,rest⟩ := capacity_spec h cur out
  have fit := h.fit
  have move := exec_copy (dst := 4) hd.value (by omega : dest o m z+n < 2^w)
  let e := d.set 4 (.inl (dest o m z+n))
  have he : Ready a o w e := hd.move (fun _ _ _ ne => Function.update_of_ne ne _ _) (fun _ _ => rfl)
  obtain ⟨t,pass,_,vals,k,mem⟩ := update_spec (s := e) (element := ratio) (b := 14)
    (v := a.tests.value) he.toBounds (p := dest o m z+n) rfl (by omega : z < 2^w)
    fit.le rfl (by
      intro i u hu
      obtain ⟨v,rv,val⟩ := ratio_spec (he.move (fun j hj _ _ => hu.keep j hj)
        (fun j hj => hu.rest j (by omega))) (fun j => (hu.rest _ (by omega)).trans (cap j)) i hu.idx
      have fr := Frame.scratch rv.within {8,9,10,11} (by decide)
      refine ⟨_,rv,val,(fr.reg 3 (by decide)).trans hu.idx,?_,fr.mem_eq⟩
      intro j hj
      obtain ⟨_,a,b,c,d⟩ := protected_ne hj
      exact fr.reg j (by simp [a,b,c,d]))
  have ht : Ready a o w t := he.move (fun j hj _ _ => k j hj) (fun j hj => mem j (by omega))
  refine ⟨_,?_,ht,⟨ht.r,ht.c,vals⟩,fun j hj => (mem j (by omega)).trans (rest j hj)⟩
  rw [show 4*n+32*z+11 = 4*n+z*13+7+(1+(1+(z*(14+3+2)+2))) by omega]
  exact run.seq (move.seq pass)

end
end UniformCut.SparseTests.RAM
