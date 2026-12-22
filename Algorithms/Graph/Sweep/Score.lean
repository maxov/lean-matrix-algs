import Algorithms.Graph.Sweep.Scan

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D}

/-- The score evaluator consumes membership immediately after the edges.
Keep the original measured copy and return a single contiguous result. -/
def move : Block :=
  .seq (.op (.copy 5 4)) <| .seq (.op (.copy 4 16)) <|
  .seq (Kernel.copy 5) <| .seq (.op (.copy 11 19)) (.op (.alu .wordSub 20 ![16,1]))

abbrev offset (m : ℕ) := m*3+1

theorem vector_part {v : Vec n} (cells : OutputsSlice s.mem 0 (request G v).cells) :
    OutputsSlice s.mem (offset m) (vectorEnc.encode (List.ofFn v)) :=
  vector_slice.mpr ⟨Scan.cell cells (Cut.vertexCount _),keys cells⟩

theorem replace_vector {S : Finset (Fin n)} (input : OutputsSlice s.mem 0 (request G x).cells)
    (ans : Holds d (scores m) (Cut.indicator S)) (rest : Outside s d (scores m) n) :
    OutputsSlice d.mem 0 (Cut.membership G S).cells := by
  let edges := (encList EnergyInput.triple).encode (request G x).edges
  have len : edges.length = offset m := (request G x).extent
  obtain ⟨a,b⟩ := MatrixAlgorithms.split (l := edges) (r := vectorEnc.encode (List.ofFn x)) input
  apply joinSlices (l := edges) (r := vectorEnc.encode (List.ofFn (Cut.indicator S)))
  · exact keepSlice a (fun i hi => rest _ (by unfold offset at len; unfold scores; omega))
  · simp only [Nat.zero_add,len] at b ⊢
    exact vector_slice.mpr ⟨(rest _ (by unfold scores offset; omega)).trans (vector_slice.mp b).1,ans⟩

theorem move_spec (space : Space w n m) (h : Result G x s) :
    ∃ d, Exec w move s d (7*n+7) ∧ d.regs 11 = .inl (out n m) ∧
      d.regs 20 = .inl (offset m) ∧ Outside s d (scores m) n ∧
      ∃ S, Optimal G x S ∧ OutputsSlice d.mem 0 (Cut.membership G S).cells := by
  have off := positions (n := n) (m := m)
  have room := space.2
  obtain ⟨S,best,ans⟩ := h.chosen
  have src := exec_copy (dst := 5) h.base (by omega : vertices n m < 2^w)
  let y := s.set 5 (.inl (vertices n m))
  have dst := exec_copy (s := y) (a := 16) (dst := 4) h.key (by omega : scores m < 2^w)
  let u := y.set 4 (.inl (scores m))
  have head : Bounds u n := ⟨h.one,h.len⟩
  obtain ⟨d,cp,_,cells,keep,rest⟩ := copy_spec (p := scores m) (q := vertices n m)
    (src := 5) (z := fun i => .inr (Cut.indicator S i)) head rfl rfl (by decide)
    (by omega : n < 2^w) (by omega) (by omega) (.inr (by omega)) (fun j => ans j) (fun _ => rfl)
  have ptr := exec_copy (dst := 11) ((keep 19 (by decide)).trans h.ptr) (by omega : out n m < 2^w)
  have sub := exec_wordSub (s := d.set 11 (.inl (out n m))) (dst := 20) (a := 16) (b := 1)
    ((keep 16 (by decide)).trans h.key) ((keep 1 (by decide)).trans h.one)
    (by omega : scores m < 2^w) (by omega)
  rw [show 7*n+7 = 1+(1+((1+(n*7+2))+(1+1))) by omega]
  exact ⟨_,src.seq (dst.seq (cp.seq (ptr.seq sub))),rfl,rfl,rest,_,best,
    replace_vector h.input (S := S) cells rest⟩

abbrev scoredEnc : ValueEncoding real (List ℝ × Cut.Score) := encProd vectorEnc Cut.outputEnc

theorem combined {S : Finset (Fin n)} (space : Space w n m)
    (base : s.regs 20 = .inl (offset m)) (ptr : s.regs 11 = .inl (out n m))
    (cells : OutputsSlice s.mem 0 (Cut.membership G S).cells)
    (score : slice 11 Cut.outputEnc w (Cut.score G S) s) :
    slice 20 scoredEnc w (List.ofFn (Cut.indicator S),Cut.score G S) s := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have pos : offset m+(n+1) = out n m := by unfold offset; omega
  obtain ⟨p,reg,_,bound,result,valid⟩ := score
  have eq : p = out n m := Sum.inl.inj (reg.symm.trans ptr)
  subst p
  have left := vector_part (G := G) (v := Cut.indicator S) cells
  refine ⟨_,base,by omega,?_,?_,?_⟩
  · rw [scoredEnc,encProd_encode,List.length_append,vector_length]
    rw [← Nat.add_assoc,pos]; exact bound
  · exact joinSlices left (by rw [vector_length,pos]; exact result)
  · intro v hv
    rw [scoredEnc,encProd_encode,List.mem_append,vector_cells] at hv
    rcases hv with hv|hv
    · rcases List.mem_cons.mp hv with rfl|hv
      · exact decide_eq_true (by omega : n < 2^w)
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      rfl
    exact valid v hv

def scored : Block := .seq program (.seq move Cut.scoreAt)

def scoredTime (n m : ℕ) := time n m+13*n+17*m+37

theorem scored_spec (nonconst : ∃ i j, x i < x j) (space : Space w n m)
    (cells : OutputsSlice s.mem 0 (request G x).cells) :
    ∃ t, ExecWithin w scored s t (scoredTime n m) ∧ Outside s t (scores m) (5*n+2) ∧
      ∃ S, Optimal G x S ∧ OutputsSlice t.mem 0 (Cut.membership G S).cells ∧
        slice 20 scoredEnc w (List.ofFn (Cut.indicator S),Cut.score G S) t := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have wide := space.1
  obtain ⟨d,run,h,rest⟩ := program_spec nonconst space cells
  obtain ⟨e,copy,ptr,base,frame,S,best,input⟩ := move_spec space h
  have hn : 0 < n := by obtain ⟨i,_⟩ := nonconst; exact Nat.zero_lt_of_lt i.isLt
  have len : (Cut.membership G S).cells.length = out n m := by
    rw [EnergyInput.size]; change m*3+1+(n+1) = out n m; omega
  obtain ⟨t,score,kept,val,last⟩ := Cut.evaluate_keep G S (by omega : 6 ≤ w) input ptr len.le (by omega)
  have save (i : Reg) (hi : i = 11 ∨ i = 20) : t.regs i = e.regs i := by
    apply Frame.reg_of_untouched score
    rcases hi with rfl|rfl <;>
      simp [Cut.scoreAt,Cut.tally,Energy.setup,Energy.body,Energy.readVertex,loadAt,Cut.initCount,
        Cut.countStep,Cut.normalize,takeMin,replaceIf,Cut.emit,checkedDiv,storeAt,Frame.destination]
  exact ⟨_,(run.seq (copy.within.seq score)).mono (by unfold scoredTime; omega),
    fun j hj => (last _ (by omega)).trans ((frame _ (by omega)).trans (rest _ (by omega))),
    S,best,kept,combined space ((save 20 (.inr rfl)).trans base) ((save 11 (.inl rfl)).trans ptr)
      kept val⟩


end
end GraphAlgorithms.Sweep
