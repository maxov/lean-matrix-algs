import GraphAlgorithms.Sampled.Online.Setup.Digit

/-! Overwrite the three real inputs with their computed word parameters.
Register 22 also holds the bit count expected by the word source. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

def write : Block :=
  .seq (storeAt 13 21 4 0) (.seq (storeAt 18 21 5 0) (storeAt 23 21 6 0))

theorem write_spec (room : Room n m w δ η ε) (hn : 1 < n)
    (h : Settings n m δ η ε s) (data : OutputsSlice s.mem 0 (payload G b))
    (zero : s.mem (offset n m+1+1+1) = .inl 0) :
    ∃ t, Exec w write s t 6 ∧ t.regs 0 = .inl 0 ∧ t.regs 22 = .inl (bits n m δ η) ∧
      OutputsSlice t.mem 0 (input G b (precision ε) (copies n δ η) (2^bits n m δ η)) := by
  have fit : offset n m+3 < 2^w := room.base
  have r : copies n δ η < 2^w := (Nat.le_mul_of_pos_left _ (by omega : 0 < m+n)).trans_lt
    ((Nat.lt_succ_self _).trans room.capacity)
  refine ⟨_,thenDo 4 (exec_storeWordAt h.ptr h.zero (by omega) (by decide) h.p room.p) <|
    thenDo 2 (exec_storeWordAt (a := offset n m+1) (i := 0) (j := copies n δ η)
      (by exact h.next) (by exact h.zero) (by omega) (by decide) (by exact h.r) r)
      (exec_storeWordAt (a := offset n m+1+1) (i := 0) (j := 2^bits n m δ η)
        (by exact h.last) (by exact h.zero) (by omega) (by decide) (by exact h.size) room.radix),
    h.zero,h.width,?_⟩
  change OutputsSlice _ 0 ((payload G b ++ _) ++ _)
  rw [List.append_assoc]
  apply joinSlices
  · apply keepSlice data
    intro i hi
    rw [length] at hi
    simp [Data.write,Data.set,Function.update_of_ne,show i ≠ offset n m+1+1 by omega,
      show i ≠ offset n m+1 by omega,show i ≠ offset n m by omega]
  rw [zero_add,length]
  simp [Data.write,Data.set,Function.update_apply]
  refine ⟨by omega,by split_ifs <;> omega,?_⟩
  simp [OutputsSlice]

def preludeCode : Block := .seq parse (.seq parameters (.seq (.seq splitCode digitCode) write))

theorem prefix_spec (hn : 1 < n) (he : 0 < η) (ep : 0 < ε)
    (room : Room n m w δ η ε) (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (raw G b δ η ε)) :
    ∃ t, ExecWithin w preludeCode s t (prefixTime n m δ η ε) ∧ t.regs 0 = .inl 0 ∧
      t.regs 22 = .inl (bits n m δ η) ∧
      OutputsSlice t.mem 0 (input G b (precision ε) (copies n δ η) (2^bits n m δ η)) := by
  obtain ⟨u,start,h,v,front,pad⟩ := parse_spec zero data he ep room
  obtain ⟨y,count,hy,c,my⟩ := parameters_spec h v room
  obtain ⟨z,set,r,mz⟩ := compute_spec hy c room hn he
  obtain ⟨t,save,out⟩ := write_spec (G := G) (b := b) room hn r
    (by rw [mz,my]; exact front) (by rw [mz,my]; exact pad)
  refine ⟨_,(start.seq (count.seq (set.seq save))).within.mono ?_,out⟩
  unfold prefixTime digitTime paramTime
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
