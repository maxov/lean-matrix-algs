import Algorithms.Laplacian.Resistance.Solve
import Algorithms.Laplacian.Resistance.Query

/-! Append the original weight unit to the solved table. A query needs
only the two endpoint numbers appended to this returned slice. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim.Accelerated RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r p w : ℕ} {G : Graph n m} {s : BatchState} {A : Dense.Mat r n}

def answerEnc := encProd Dense.tableEnc encReal

def answer (G : Graph n m) (A : Dense.Mat r n) : Dense.Table × ℝ :=
  (⟨r,n,A⟩,G.unitWeight)

theorem query_answer (G : Graph n m) (A : Dense.Mat r n) (u v : Fin n) :
    queryInput G A u v = answerEnc.encode (answer G A) ++ [.inl u.val,.inl v.val] := by
  change _ = (Dense.tableEnc.encode ⟨r,n,A⟩ ++ [Sum.inr (α := ℕ) G.unitWeight]) ++ _
  rw [List.append_assoc]
  rfl

private def finish : Block :=
  .seq COO.locate <| .seq (.op (.load 3 12)) <| .seq (.op (.alu .wordAdd 2 ![23,1])) <|
  .seq (.op (.alu .wordAdd 2 ![2,1])) <| .seq (.op (.load 4 2)) <|
  .seq (.op (.alu .wordAdd 2 ![2,1])) (storeAt 3 5 2 4)

def storeScale : BatchCode := Registers.rename (Registers.initial (by decide : 24 ≤ 32)) finish

theorem storeScale_spec (h : Solved G A p s) (gap : COO.width m+1 ≤ p)
    (hn : n < 2^w) (hr : r < 2^w) (room : p+3+r*n < 2^w) :
    ∃ t, Exec w storeScale s t 17 ∧ slice 23 answerEnc w (answer G A) t := by
  obtain ⟨_,scale⟩ := splitCells (l := Edges.graphEnc.encode ⟨n,m,G.inUnits⟩)
    (t := [Sum.inr (α := ℕ) G.unitWeight]) h.scaled
  rw [graph_length,zero_add,outputsSlice_cons] at scale
  have len := (COO.unpack_arrays (s := low s) (A := G.inUnits.coords)
    (scaled_cells (s := s) h.scaled)).1
  obtain ⟨d,loc,header,mem⟩ := COO.locate_spec (s := low s) h.zero len
    (by omega : COO.width m < 2^w)
  have ptr := (Frame.saved loc.within 23 (by decide)).trans h.base
  have run : ∃ t, Exec w finish (low s) t 17 ∧ t.regs 23 = .inl p ∧
      t.mem (p+3+r*n) = .inr G.unitWeight ∧ ∀ j, j < p+3+r*n → t.mem j = s.mem j := by
    refine ⟨_,loc.seq <| thenDo 6 (exec_read (v := .inr G.unitWeight)
      header.w ((congrFun mem _).trans scale.1) (by omega) rfl) <|
      thenDo 5 (exec_wordAdd (u := p) (v := 1) (by exact ptr) (by exact header.one) (by omega)) <|
      thenDo 4 (exec_wordAdd (u := p+1) (v := 1) rfl (by exact header.one) (by omega)) <|
      thenDo 3 (exec_read (a := p+2) (v := .inl (r*n)) rfl
        ((congrFun mem _).trans h.values.len) (by omega) (decide_eq_true (by omega))) <|
      thenDo 2 (exec_wordAdd (u := p+2) (v := 1) rfl (by exact header.one) (by omega))
        (exec_storeFieldAt (a := p+3) (i := r*n) (x := G.unitWeight) rfl rfl room (by decide) rfl),
      ptr,Function.update_self ..,fun j hj => (Function.update_of_ne hj.ne _ _).trans
        (congrFun mem _)⟩
  obtain ⟨a,ex,base,last,frame⟩ := run
  obtain ⟨t,go,eq,_⟩ := Registers.invoke (x := s) (by decide : 24 ≤ 32) ex
  subst a
  obtain ⟨_,_,_,_,_,valid⟩ := Dense.table_result (s := low s) (ret := 23)
    h.base room.le hr hn h.values
  refine ⟨_,go,p,base,by omega,?_,?_,?_⟩
  · change p+(Dense.tableEnc.encode ⟨r,n,A⟩ ++ [Sum.inr (α := ℕ) G.unitWeight]).length ≤ 2^w
    rw [List.length_append,Dense.table_length,List.length_singleton]
    dsimp
    omega
  · change OutputsSlice t.mem p (Dense.tableEnc.encode ⟨r,n,A⟩ ++ [Sum.inr (α := ℕ) G.unitWeight])
    apply joinSlices
    · apply Record.keepSlice (Dense.table_slice.mpr h.values)
      intro j _ hj
      rw [Dense.table_length] at hj
      dsimp at hj
      exact frame j (by omega)
    rw [Dense.table_length,outputsSlice_cons,← Nat.add_assoc]
    exact ⟨last,by simp [OutputsSlice]⟩
  intro x hx
  change x ∈ (Dense.tableEnc.encode ⟨r,n,A⟩ ++ [Sum.inr (α := ℕ) G.unitWeight]) at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact valid x hx
  obtain rfl := List.mem_singleton.mp hx
  rfl

end GraphAlgorithms.Graph.Resistance
