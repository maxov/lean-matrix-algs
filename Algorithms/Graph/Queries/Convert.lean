import Algorithms.Graph.Queries.Level

/-! Convert the stored hierarchy into a callable operator. Each level reads
the same interleaved edge stream. The extra cell used by the boundary
scanner is overwritten by the next level. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Queries
open MatrixAlgorithms Kernel Indexed RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) {w p q r a x n k : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "enumV" => Fintype.equivFin V

def edgeStream := Boundary.cells G.endpoints

omit [DecidableEq V] in
@[simp] theorem edgeStream_length : (edgeStream G).length = M*3 := by
  simp [edgeStream,Boundary.cells_length,endpoints]

def startScan (p q r m : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 5 (.word p))) <|
  .seq (.op (.const 6 (.word q))) <| .seq (.op (.const 7 (.word r)))
    (.op (.const 12 (.word (r+m*3))))

def convert (n m p q r : ℕ) : Block :=
  .seq (fillAt (n+1) p 0) <| .seq (startScan p q r m) <|
  .seq Boundary.scan (zipAt n p p p invert)

theorem convert_spec (P : V → V) (wide : 1 < 2^w)
    (sep : p+N < q) (low : q+N ≤ r) (room : r+M*3 < 2^w)
    (row : OutputsSlice s.mem q (Refinement.row enumV P))
    (edges : OutputsSlice s.mem r (edgeStream G)) :
    ∃ t, ExecWithin w (convert N M p q r) s t (19*N+22*M+27) ∧
      Holds t p (weights G P) ∧ Outside s t p (N+1) := by
  obtain ⟨d,clear,zeros,mem⟩ := fillAt_spec s wide (by omega : p+(N+1) < 2^w) 0
  have start : ∃ u, Exec w (startScan p q r M) d u 5 ∧ u.regs 5 = .inl p ∧
      u.regs 6 = .inl q ∧ u.regs 7 = .inl r ∧ u.regs 1 = .inl 1 ∧
      u.regs 12 = .inl (r+M*3) ∧ u.mem = d.mem :=
    ⟨_,thenDo 4 (exec_word wide) <| thenDo 3 (exec_word (by omega : p < 2^w)) <|
      thenDo 2 (exec_word (by omega : q < 2^w)) <| thenDo 1 (exec_word (by omega : r < 2^w))
        (exec_word room),rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,set,base,ptr,cur,one,last,same⟩ := start
  have away : Outside s u p (N+1) := fun j hj => (congrFun same j).trans (mem j hj)
  have table : Boundary.Totals u p (0 : Option (Fin N) → ℝ) := by
    intro i
    have z := zeros ⟨Boundary.key i,Nat.lt_succ_of_le (Boundary.key_le i)⟩
    rw [same]
    simpa only [Rat.cast_zero,Pi.zero_apply] using z
  have ids : Boundary.Keys u q (keys P) := fun i =>
    (away (q+i.val) (by omega)).trans (((Refinement.row_at enumV).mp row) i)
  have size : (Boundary.cells G.endpoints).length = M*3 := edgeStream_length G
  rw [← size] at last
  obtain ⟨v,run,cap,frame⟩ := Boundary.scan_spec (w := w) (by omega) (by omega) (by omega)
    base ptr cur one last (Record.keepSlice edges (fun j lo _ => away j (by omega))) ids sep table
  have values : Holds v p (COO.flatten (fun i => G.cut (block P i))) := by
    rw [← cuts]
    exact fun i => cap (some i)
  obtain ⟨t,go,out,rest⟩ := zipAt_spec invert_spec values values wide (by omega) (by omega)
    (by omega : p+N < 2^w) (.inr le_rfl) (.inr le_rfl)
  rw [show G.endpoints.length = M by simp [endpoints]] at run
  refine ⟨_,(clear.seq (set.seq (run.seq go))).within.mono ?_,out,
    fun j hj => (rest j (by omega)).trans ((frame.mem j (by simp; omega)).trans (away j hj))⟩
  omega

def prepare (n m r : ℕ) : ℕ → ℕ → ℕ → Block
  | 0, _, _ => .skip
  | k+1, p, q => .seq (convert n m p q r) (prepare n m r k (p+n) (q+n))

/-- The table occupies k*n cells. The owner labels and all caller inputs
survive the conversion. -/
theorem prepare_spec (ps : List (V → V)) (wide : 1 < 2^w) (sep : p+ps.length*N < q)
    (low : q+ps.length*N ≤ r) (room : r+M*3 < 2^w)
    (rows : OutputsSlice s.mem q (owners ps)) (edges : OutputsSlice s.mem r (edgeStream G)) :
    ∃ t, ExecWithin w (prepare N M r ps.length p q) s t (ps.length*(19*N+22*M+27)) ∧
      OutputsSlice t.mem p (factors G ps) ∧ Outside s t p (ps.length*N+1) := by
  induction ps generalizing p q s with
  | nil =>
    exact ⟨s,⟨0,Nat.zero_le _,.skip⟩,by simp [factors,OutputsSlice],
      fun _ _ => rfl⟩
  | cons P ps ih =>
    rw [List.length_cons,Nat.succ_mul] at sep low
    obtain ⟨row,tail⟩ := MatrixAlgorithms.split
      (l := Refinement.row enumV P) (r := owners ps) rows
    rw [Refinement.row_length] at tail
    obtain ⟨u,step,out,keep⟩ := convert_spec (p := p) G P wide (by omega) (by omega) room row edges
    obtain ⟨t,next,more,rest⟩ := ih (p := p+N) (q := q+N) (s := u) (by omega) (by omega)
      (Record.keepSlice tail fun j lo _ => keep j (by omega))
      (Record.keepSlice edges fun j lo _ => keep j (by omega))
    simp only [List.length_cons,Nat.succ_mul ps.length,prepare]
    refine ⟨_,(step.seq next).mono ?_,?_,fun j hj =>
      (rest j (by omega)).trans (keep j (by omega))⟩
    · omega
    change OutputsSlice _ _ (fieldCells (weights G P) ++ factors G ps)
    apply joinSlices
    · exact Record.keepSlice out.cells fun j _ hi => rest j (.inl (by simpa using hi))
    rwa [fieldCells_length]

end GraphAlgorithms.Congestion.Network.Queries
