import Algorithms.Laplacian.Execution.Setup.Schedule

/-! Locate the user parameters after the graph and demand vector. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

def payload (G : Graph n m) (b : Vec n) : Cells :=
  (G.cells ++ (.inl n :: List.replicate n (.inl 0))) ++ vectorEnc.encode (List.ofFn b)

def raw (G : Graph n m) (b : Vec n) (δ η ε : ℝ) : Cells :=
  payload G b ++ [.inr δ,.inr η,.inr ε,.inl 0]

def offset (n m : ℕ) := COO.width m+n+n+1

theorem length (G : Graph n m) (b : Vec n) : (payload G b).length = offset n m := by
  have len : G.cells.length = COO.height m := COO.triples_length G.coords
  rw [payload,List.length_append,List.length_append,len,List.length_cons,
    List.length_replicate,vector_length]
  unfold offset COO.width
  omega

structure Header (n m : ℕ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  edges : s.regs 2 = .inl m
  vertices : s.regs 3 = .inl n
  ptr : s.regs 4 = .inl (offset n m)
  next : s.regs 5 = .inl (offset n m+1)
  last : s.regs 6 = .inl (offset n m+1+1)

structure Values (δ η ε : ℝ) (s : D) : Prop where
  exp : s.regs 7 = .inr δ
  factor : s.regs 8 = .inr η⁻¹
  solve : s.regs 9 = .inr ε⁻¹
  unit : s.regs 10 = .inr 1

def addresses : Block :=
  .seq (.op (.load 3 14)) <| .seq (.op (.alu .wordAdd 4 ![12,3])) <|
  .seq (.op (.alu .wordAdd 4 ![4,3])) <| .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.alu .wordAdd 5 ![4,1])) (.op (.alu .wordAdd 6 ![5,1]))

theorem addresses_spec (h : COO.Located s m) (cell : s.mem (COO.height m) = .inl n)
    (fit : offset n m+3 < 2^w) :
    ∃ t, Exec w addresses s t 6 ∧ Header n m t ∧ t.mem = s.mem := by
  unfold offset COO.width at fit
  refine ⟨_,thenDo 5 (exec_read h.h cell (by omega) (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 4 (exec_wordAdd (u := COO.width m) (v := n) (by exact h.w) rfl (by unfold COO.width; omega)) <|
    thenDo 3 (exec_wordAdd (u := COO.width m+n) (v := n) rfl rfl (by unfold COO.width; omega)) <|
    thenDo 2 (exec_wordAdd (u := COO.width m+n+n) (v := 1) rfl (by exact h.one) (by unfold COO.width; omega)) <|
    thenDo 1 (exec_wordAdd (u := offset n m) (v := 1) rfl (by exact h.one) (by unfold offset COO.width; omega))
    (exec_wordAdd (u := offset n m+1) (v := 1) rfl (by exact h.one) (by unfold offset COO.width; omega)),
    ⟨h.zero,h.one,h.len,rfl,rfl,rfl,rfl⟩,rfl⟩

def read : Block :=
  .seq (.op (.load 7 4)) <| .seq (.op (.load 8 5)) <| .seq (.op (.load 9 6)) <|
  .seq (.op (.const 10 (.rational 1))) <| .seq (.op (.alu .div 8 ![10,8]))
    (.op (.alu .div 9 ![10,9]))

theorem read_spec (h : Header n m s) (he : 0 < η) (ep : 0 < ε)
    (tail : OutputsSlice s.mem (offset n m) [.inr δ,.inr η,.inr ε,.inl 0])
    (fit : offset n m+3 < 2^w) :
    ∃ t, Exec w read s t 6 ∧ Header n m t ∧ Values δ η ε t ∧ t.mem = s.mem := by
  simp only [outputsSlice_cons] at tail
  refine ⟨_,thenDo 5 (exec_read h.ptr tail.1 (by omega) rfl) <|
    thenDo 4 (exec_read (a := offset n m+1) (v := .inr η) (by exact h.next) (by exact tail.2.1) (by omega) rfl) <|
    thenDo 3 (exec_read (a := offset n m+1+1) (v := .inr ε) (by exact h.last) (by exact tail.2.2.1) (by omega) rfl) <|
    thenDo 2 exec_one <| thenDo 1 (exec_div (x := 1) rfl rfl he.ne') (exec_div (x := 1) rfl rfl ep.ne'),
    ⟨h.zero,h.one,h.edges,h.vertices,h.ptr,h.next,h.last⟩,⟨rfl,?_,?_,rfl⟩,rfl⟩
  all_goals rw [← one_div]; rfl

def parse : Block := .seq COO.locate (.seq addresses read)

theorem parse_fits (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (raw G b δ η ε))
    (he : 0 < η) (ep : 0 < ε) (fit : offset n m+3 < 2^w) :
    ∃ t, Exec w parse s t 22 ∧ Header n m t ∧ Values δ η ε t ∧
      OutputsSlice t.mem 0 (payload G b) ∧ t.mem (offset n m+1+1+1) = .inl 0 := by
  obtain ⟨front,last⟩ := MatrixAlgorithms.split data
  obtain ⟨left,_⟩ := MatrixAlgorithms.split front
  obtain ⟨edges,pad⟩ := MatrixAlgorithms.split left
  have len : G.cells.length = COO.height m := COO.triples_length G.coords
  rw [zero_add,len,outputsSlice_cons] at pad
  rw [zero_add, length] at last
  obtain ⟨num,_⟩ := COO.unpack_arrays (A := G.coords) edges
  obtain ⟨d,loc,h,mem⟩ := COO.locate_spec zero num (by unfold offset at fit; omega : COO.width m < 2^w)
  obtain ⟨u,set,hu,mu⟩ := addresses_spec h ((congrFun mem _).trans pad.1) fit
  obtain ⟨v,run,hv,val,mv⟩ := read_spec hu he ep (δ := δ) (by rw [mu,mem]; exact last) fit
  refine ⟨v,loc.seq (set.seq run),hv,val,by rw [mv,mu,mem]; exact front,?_⟩
  rw [mv,mu,mem]
  simp only [outputsSlice_cons] at last
  exact last.2.2.2.1

theorem parse_spec (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (raw G b δ η ε))
    (he : 0 < η) (ep : 0 < ε) (room : Room n m w δ η ε) :
    ∃ t, Exec w parse s t 22 ∧ Header n m t ∧ Values δ η ε t ∧
      OutputsSlice t.mem 0 (payload G b) ∧ t.mem (offset n m+1+1+1) = .inl 0 := by
  exact parse_fits zero data he ep room.base

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
