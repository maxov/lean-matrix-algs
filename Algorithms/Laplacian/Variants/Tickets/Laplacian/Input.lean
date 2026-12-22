import Algorithms.Laplacian.Factor.Storage.Setup.Input
import Algorithms.Laplacian.Elimination.Theory.Incidence.Laplacian

/-! An unshifted input reserves n word cells after the vertex count.
The program initializes them with field zeros before the first read. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Laplacian
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m r w : ℕ} (G : Graph n m) (b : Vec n) (p : ℕ) (u : LapTape n m r)

def problem : Refinement.Problem := ⟨⟨⟨n,m,G,0⟩,b⟩,p⟩

def input : Cells :=
  (((G.cells ++ (.inl n :: List.replicate n (.inl 0))) ++
    vectorEnc.encode (List.ofFn b)) ++ [.inl p]) ++
      (.inl r :: vectorEnc.encode (List.ofFn (tickets u)))

def prepare : Block :=
  .seq COO.locate <| .seq (.op (.load 14 14)) <| .seq (.op (.const 8 (.rational 0)))
    (alloc 12 14 11 1 8)

def prepTime (n : ℕ) := 4*n + 15

theorem prepare_frame {s : D} {tail : Cells} (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (G.cells ++ (.inl n :: List.replicate n (.inl 0)) ++ tail))
    (room : COO.width m + n < 2^w) :
    ∃ t, Exec w prepare s t (prepTime n) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (G.cells ++ vectorEnc.encode (List.ofFn (0 : Vec n)) ++ tail) ∧
      (∀ i, COO.width m+n ≤ i → t.mem i = s.mem i) := by
  obtain ⟨left,last⟩ := MatrixAlgorithms.split data
  obtain ⟨edges,pad⟩ := MatrixAlgorithms.split left
  have len : G.cells.length = COO.height m := COO.triples_length G.coords
  rw [zero_add,len,outputsSlice_cons] at pad
  obtain ⟨num,_⟩ := COO.unpack_arrays (A := G.coords) edges
  obtain ⟨d,loc,h,mem⟩ := COO.locate_spec zero num (by omega : COO.width m < 2^w)
  have read := exec_read (dst := 14) h.h ((congrFun mem _).trans pad.1)
    (by unfold COO.width at room; omega : COO.height m < 2^w)
    (decide_eq_true (by omega : n < 2^w))
  let e := (d.set 14 (.inl n)).set 8 (.inr 0)
  obtain ⟨t,fill,_,_,_,arr,fr⟩ := alloc_spec (s := e) (ptr := 12) (len := 14)
    (limit := 11) (one := 1) (value := 8) (v := .inr 0)
    h.w rfl h.one rfl room rfl (by decide) (by decide) (by decide)
  have outside (i : ℕ) (hi : i < COO.width m ∨ COO.width m+n ≤ i) : t.mem i = s.mem i :=
    (fr.mem i (by simp; omega)).trans (congrFun mem i)
  rw [prepTime,show 4*n+15 = 10+(1+(1+(4*n+3))) by omega]
  refine ⟨_,loc.seq (read.seq (exec_zero.seq fill)),(fr.reg 0 (by decide)).trans h.zero,?_,fun i hi => outside i (.inr hi)⟩
  apply joinSlices
  · apply joinSlices
    · exact keepSlice edges (fun i hi => outside _ (.inl (by unfold COO.width; omega)))
    rw [len,zero_add,vector_slice]
    exact ⟨(outside _ (.inl (by unfold COO.width; omega))).trans pad.1,fun i => arr i i.isLt⟩
  rw [List.length_append,vector_length,len,zero_add]
  rw [List.length_append,List.length_cons,List.length_replicate,len,zero_add] at last
  exact keepSlice last (fun i _ => outside _ (.inr (by unfold COO.width; omega)))

theorem prepare_cells {s : D} {tail : Cells} (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (G.cells ++ (.inl n :: List.replicate n (.inl 0)) ++ tail))
    (room : COO.width m + n < 2^w) :
    ∃ t, Exec w prepare s t (prepTime n) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (G.cells ++ vectorEnc.encode (List.ofFn (0 : Vec n)) ++ tail) := by
  obtain ⟨t,run,z,out,_⟩ := prepare_frame G zero data room
  exact ⟨t,run,z,out⟩

theorem prepare_spec (wide : r < 2^w) (fit : (arena (problem G b p) r).high < 2^w) :
    ∃ t, Exec w prepare (MatrixAlgorithms.initial (input G b p u)) t (prepTime n) ∧
      Source (problem G b p) r u w t := by
  let a := problem G b p
  have size : (arena a r).tickets = COO.width m+n+1+n+1+1+1 := rfl
  have layout := (arena a r).layout
  change (arena a r).high < 2^w at fit
  let rest : Cells := .inl r :: vectorEnc.encode (List.ofFn (tickets u))
  let s := MatrixAlgorithms.initial (input G b p u)
  have h : OutputsSlice s.mem 0 (input G b p u) := initial_slice _
  unfold input at h
  rw [List.append_assoc,List.append_assoc] at h
  obtain ⟨t,run,z,out⟩ := prepare_cells G rfl h (by omega : COO.width m+n < 2^w)
  rw [← List.append_assoc,← List.append_assoc] at out
  obtain ⟨sys,suffix⟩ := MatrixAlgorithms.split (l := Refinement.enc.encode a) (r := rest) out
  rw [Refinement.size,zero_add] at suffix
  unfold rest at suffix
  rw [outputsSlice_cons,vector_slice] at suffix
  exact ⟨_,run,z,sys,suffix.1,loaded suffix.2.2,wide,fit⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Laplacian
