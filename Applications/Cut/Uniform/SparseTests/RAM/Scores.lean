import Applications.Cut.Uniform.SparseTests.RAM.Product
import Applications.Cut.Uniform.Game.Theory.Metered
import Algorithms.Matrix.Vector.Total

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

variable {a : Stream n m z} {K : ℝ} {med : Vec m} {x : Vec n}

def sketch : Block :=
  .seq Vector.singleSetup <| .seq (.op (.const 18 (.word 1))) <|
  .seq (.op (.const 19 (.rational 1))) <| .seq (.op (.alu .add 19 ![19,19]))
    (update (.seq (loadAt 8 10 4 3) <| .seq (.op (.alu .mul 8 ![19,8])) <|
      .seq (.op (.alu .add 8 ![8,19])) (.op (.alu .mul 8 ![8,8]))))

theorem sketch_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn med)))
    (wide : 8 ≤ w) (size : m+1 < 2^w) :
    ∃ t, Exec w sketch s t (10*m+9) ∧ Bounds t m ∧ t.regs 18 = .inl 1 ∧
      Holds t 1 (Pricing.sketch ∘ med) ∧ (∀ j, m+1 ≤ j → t.mem j = s.mem j) := by
  obtain ⟨d,start,h,out,_,data,mem⟩ := Vector.single_spec zero input wide size.le
  let e := ((d.set 18 (.inl 1)).set 19 (.inr 1)).set 19 (.inr (1+1))
  have hd : Bounds e m := ⟨h.one,h.len⟩
  have two : e.regs 19 = .inr 2 := by simp [e,Data.set,one_add_one_eq_two]
  obtain ⟨t,r,_,val,k,rest⟩ := update_spec (b := 5) (p := 1) (v := Pricing.sketch ∘ med)
    (element := .seq (loadAt 8 10 4 3) <| .seq (.op (.alu .mul 8 ![19,8])) <|
      .seq (.op (.alu .add 8 ![8,19])) (.op (.alu .mul 8 ![8,8])))
    hd out (by omega : m < 2^w) (by omega) rfl (by
      intro i f hf
      have ld := exec_loadFieldAt (dst := 8) (tmp := 10) ((hf.keep 4 (by decide)).trans out)
        hf.idx (by omega : 1+i.val < 2^w) ((hf.rest _ (by omega)).trans (data i))
      have c := (hf.keep 19 (by decide)).trans two
      refine ⟨_,ld.seq <| thenDo 2 (exec_mul (x := 2) (y := med i) (by exact c) rfl) <|
        thenDo 1 (exec_add (x := 2*med i) (y := 2) rfl (by exact c))
          (exec_mul (x := 2*med i+2) (y := 2*med i+2) rfl rfl),rfl,hf.idx,?_,rfl⟩
      intro l hl
      obtain ⟨_,a,_,b,_⟩ := protected_ne hl
      simp [Data.set,a,b])
  rw [show 10*m+9 = 3+(1+(1+(1+(1+(m*(5+3+2)+2))))) by omega]
  exact ⟨_,start.seq ((exec_word (by omega : 1 < 2^w)).seq (exec_one.seq
    ((exec_add (x := 1) (y := 1) rfl rfl).seq r))),
    ⟨(k 1 (by decide)).trans hd.one,(k 2 (by decide)).trans hd.len⟩,k 18 (by decide),val,
    fun j hj => (rest j (by omega)).trans (congrFun mem j)⟩

def weightPtr (m : ℕ) := m+1+1+1
def offset (n m : ℕ) := weightPtr m+n

def stepStart : Block :=
  .seq (.op (.alu .wordAdd 20 ![2,1])) <| .seq (.op (.load 19 20)) <|
  .seq (.op (.alu .wordAdd 20 ![20,1])) <| .seq (.op (.load 17 20)) <|
  .seq (.op (.alu .wordAdd 20 ![20,1])) (.op (.alu .wordAdd 17 ![20,17]))

theorem stepStart_spec (h : Bounds s m) (k : s.mem (m+1) = .inr K)
    (len : s.mem (m+1+1) = .inl n) (fit : offset n m < 2^w) :
    ∃ t, Exec w stepStart s t 6 ∧ t.regs 1 = .inl 1 ∧ t.regs 17 = .inl (offset n m) ∧
      t.regs 19 = .inr K ∧ t.regs 20 = .inl (weightPtr m) ∧ t.mem = s.mem := by
  unfold offset weightPtr at fit
  exact ⟨_,thenDo 5 (exec_wordAdd h.len h.one (by omega)) <|
    thenDo 4 (exec_read (a := m+1) rfl k (by omega) rfl) <|
    thenDo 3 (exec_wordAdd (u := m+1) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 2 (exec_read (a := m+1+1) rfl len (by omega) (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 1 (exec_wordAdd (u := m+1+1) (v := 1) rfl (by exact h.one) (by omega))
      (exec_wordAdd (u := weightPtr m) (v := n) rfl rfl fit),h.one,rfl,rfl,rfl,rfl⟩

end
end UniformCut.SparseTests.RAM
