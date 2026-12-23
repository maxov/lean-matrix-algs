import Algorithms.Graph.Electrical.Power.Input

namespace GraphAlgorithms.Electrical.Power
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m w p j k : ℕ} {s t : D} {G : Graph n m} {x y : Vec n}

abbrev outputEnc : ValueEncoding real (List ℝ × ℕ × ℕ) :=
  encProd vectorEnc (encProd encWord encWord)

def finish : Block :=
  .seq COO.locate <| .seq (.op (.load 2 14)) <| .seq (storeAt 21 8 12 2)
    (storeAt 22 9 8 1)

theorem finish_spec {b : ℕ} (h : Live G x k j b s) (bit : b < 2^w)
    (index : j < 2^w) (space : LapMatrix.stop n m+1 < 2^w) :
    ∃ t, Exec w finish s t 15 ∧
      slice 14 outputEnc w (List.ofFn x,b,j) t := by
  obtain ⟨len,_,dim,rhs⟩ := unpack h.data
  have small := space
  unfold LapMatrix.stop COO.width at small
  obtain ⟨d,init,hd,mem⟩ := COO.locate_spec (z := m) h.zero len
    (by unfold COO.width; omega : COO.width m < 2^w)
  have read := exec_read (dst := 2) hd.h ((congrFun mem _).trans dim)
    (by omega : COO.height m < 2^w) (decide_eq_true (by omega : n < 2^w))
  have first := exec_storeWordAt (s := d.set 2 (.inl n)) (a := COO.width m) (i := n)
    (tmp := 8) (base := 12) (index := 2) (src := 21) hd.w rfl
    (by omega : LapMatrix.stop n m < 2^w) (by decide) ((Frame.saved init.within 21 (by decide)).trans h.bit) bit
  let p := LapMatrix.stop n m
  let e := ((d.set 2 (.inl n)).set 8 (.inl p)).write p (.inl b)
  have next := exec_storeWordAt (s := e) (a := p) (i := 1) (base := 8) (index := 1)
    (tmp := 9) (src := 22) rfl hd.one space (by decide)
    ((Frame.saved init.within 22 (by decide)).trans h.index) index
  let t := (e.set 9 (.inl (p+1))).write (p+1) (.inl j)
  have old (i) (hi : i < p) : t.mem i = s.mem i :=
    (Function.update_of_ne (by omega : i ≠ p+1) _ _).trans
      ((Function.update_of_ne hi.ne _ _).trans (congrFun mem _))
  have eq : COO.height m+1+n = p := rfl
  have v : OutputsSlice t.mem (COO.height m) (vectorEnc.encode (List.ofFn x)) :=
    vector_slice.mpr ⟨(old _ (by omega)).trans dim,fun i => (old _ (by omega)).trans (rhs i)⟩
  refine ⟨t,init.seq (read.seq (first.seq next)),COO.height m,hd.h,by omega,?_,
    joinSlices (l := vectorEnc.encode (List.ofFn x)) (r := ([.inl b,.inl j] : Cells)) v ?_,?_⟩
  · change COO.height m + (vectorEnc.encode (List.ofFn x) ++ ([.inl b,.inl j] : Cells)).length ≤ _
    rw [List.length_append, vector_length]
    simp only [List.length_cons,List.length_nil]
    omega
  · rw [vector_length,Nat.add_comm n 1,← Nat.add_assoc,eq,outputsSlice_cons,outputsSlice_cons]
    exact ⟨(Function.update_of_ne (by omega : p ≠ p+1) _ _).trans (Function.update_self ..),
      Function.update_self ..,fun i hi => by simp at hi⟩
  · change ∀ a ∈ vectorEnc.encode (List.ofFn x) ++ ([.inl b,.inl j] : Cells), admissible w a = true
    intro a ha
    rw [vector_cells] at ha
    simp only [List.mem_append,List.mem_cons,List.mem_ofFn,List.not_mem_nil,or_false] at ha
    rcases ha with (rfl|⟨i,rfl⟩)|rfl|rfl
    · exact decide_eq_true (by omega : n < 2^w)
    · rfl
    · exact decide_eq_true bit
    · exact decide_eq_true index

end
end GraphAlgorithms.Electrical.Power
