import Algorithms.Matrix.Sparse.DecodeEntry
import Algorithms.Matrix.Sparse.FromRecords

/-! Decode both address fields of a record stream in one pass. The
result can be supplied directly to the standard COO column writer. -/
noncomputable section
namespace MatrixAlgorithms.COO.Stream
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V W : Type} {row : V → ℕ} {col : W → ℕ} {xs : List (V × W × ℝ)}
    {p q w a d j k : ℕ} {s : D}

def decodeRecords : Block := .loop (belowLength 3 6) decodeEntry

theorem decodeRecords_spec (h : Decoder a d s)
    (src : s.regs 3 = .inl p) (last : s.regs 6 = .inl (p+xs.length*3))
    (dst : s.regs 4 = .inl q) (pos : 0 < d) (wide : d < 2^w)
    (rows : ∀ x ∈ xs, a+d*row x.1 < 2^w) (cols : ∀ x ∈ xs, a+d*col x.2.1 < 2^w)
    (fit : p+xs.length*3 < 2^w) (room : q+xs.length*3 < 2^w)
    (sep : p+xs.length*3 ≤ q ∨ q+xs.length*3 ≤ p)
    (data : OutputsSlice s.mem p (xs.flatMap (entry (encoded a d row) (encoded a d col)))) :
    ∃ t, ExecWithin w decodeRecords s t (xs.length*18+2) ∧ Decoder a d t ∧
      t.regs 4 = .inl (q+xs.length*3) ∧ OutputsSlice t.mem q (xs.flatMap (entry row col)) ∧
      Outside s t q (xs.length*3) := by
  have len (f : V → ℕ) (g : W → ℕ) : (xs.flatMap (entry f g)).length = xs.length*3 :=
    Record.cells_length (entry f g) (n := 3) (fun _ => rfl) xs
  obtain ⟨t,go,ok,_,_,endAt,out,keep⟩ := Record.transformCost_spec (body := decodeEntry)
    (src := 3) (last := 6) (dst := 4) (xs := xs) (fun _ => 16)
    (entry (encoded a d row) (encoded a d col)) (entry row col) (fun _ => by exact Nat.zero_lt_succ _)
    (Decoder a d) (by
      intro x hx i j u fixed ptr stop dest _ lo hi _ input
      obtain ⟨e,ex,next,addr,save,cursor,buf,frame⟩ := decodeEntry_spec fixed ptr dest pos wide
        (rows _ hx) (cols _ hx) (lo.trans_lt fit) hi input
      exact ⟨e,ex.within,next,addr,save.trans stop,cursor,buf,frame⟩)
    fit (by rwa [len]) (by rw [len]) (by rwa [len]) h src last dst data
  rw [len] at endAt keep
  rw [Record.sum_fixed] at go
  exact ⟨t,go,ok,endAt,out,keep⟩

end MatrixAlgorithms.COO.Stream
