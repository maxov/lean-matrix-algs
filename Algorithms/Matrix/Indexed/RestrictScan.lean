import Algorithms.Matrix.Indexed.RestrictLevel
import Algorithms.Machine.Record.Transform

/-! Restrict consecutive global label rows in one pass. The
direct-address scratch table can be reused between rows. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Levels
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel RAMLib.Sequence
variable {m n p q r a h w : ℕ} {s : D} {sel : Fin m → Fin n} {x : Fin n → Fin n}

def restrictScan (h : ℕ) : Block :=
  .loop (belowLength 6 13) (.seq (restrictLevel h) (.op (.alu .wordAdd 6 ![6,12])))

theorem restricted_length (sel : Fin m → Fin n) (h : ℕ) (x : Fin n → Fin n) :
    (restricted sel h x).length = m+h := by simp [restricted,words,singletons]

theorem restrictScan_spec (xs : List (Fin n → Fin n)) (pos : 0 < n)
    (head : Bounds s m) (dest : s.regs 4 = .inl p)
    (indices : s.regs 5 = .inl q) (keys : s.regs 6 = .inl r) (table : s.regs 7 = .inl a)
    (stride : s.regs 12 = .inl n) (stop : s.regs 13 = .inl (r+xs.length*n))
    (dst : p+xs.length*(m+h) ≤ a) (lo : q+m ≤ p) (hi : a+n ≤ r)
    (fit : r+xs.length*n < 2^w) (input : Indices s q sel)
    (data : OutputsSlice s.mem r (xs.flatMap words)) :
    ∃ t, ExecWithin w (restrictScan h) s t (xs.length*(m*20+h*4+10)+2) ∧
      OutputsSlice t.mem p (xs.flatMap (restricted sel h)) ∧
      (∀ i, Protected i → i ≠ 4 → i ≠ 6 → t.regs i = s.regs i) ∧
      ∀ j, j < p ∨ p+xs.length*(m+h) ≤ j → j < a ∨ a+n ≤ j → t.mem j = s.mem j := by
  let I (d : D) := (∀ i, Protected i → i ≠ 4 → i ≠ 6 → d.regs i = s.regs i) ∧ Indices d q sel
  have len (x : Fin n → Fin n) : (words x).length = n := List.length_ofFn
  have size := Record.cells_length _ (restricted_length sel h) xs
  obtain ⟨t,go,inv,_,_,_,out,fr⟩ := Record.transformFrame_spec
    (body := .seq (restrictLevel h) (.op (.alu .wordAdd 6 ![6,12]))) (src := 6) (last := 13) (dst := 4)
    (fun _ => m*20+h*4+8) words (restricted sel h) (fun x => by rwa [len]) I
    (fun j => j < a ∨ a+n ≤ j) (fun _ _ _ => by omega)
    (fun _ _ hj => by rw [size] at hj; omega) (by
      intro x _ u v d state cur fin ptr left right bound endAt _ row
      rw [len] at bound ⊢
      rw [restricted_length,size] at endAt
      rw [restricted_length]
      obtain ⟨keep,ids⟩ := state
      have b : Bounds d m :=
        ⟨(keep 1 (by decide) (by decide) (by decide)).trans head.one,
          (keep 2 (by decide) (by decide) (by decide)).trans head.len⟩
      obtain ⟨z,run,chunk,next,regs,mem⟩ := restrictLevel_spec (h := h) b ptr
        ((keep 5 (by decide) (by decide) (by decide)).trans indices) cur
        ((keep 7 (by decide) (by decide) (by decide)).trans table) (by omega : a+n < 2^w)
        (by omega) (by omega) (by omega) (by omega) ids row
      have move := exec_wordAdd (dst := 6) ((regs 6 (by decide) (by decide)).trans cur)
        ((regs 12 (by decide) (by decide)).trans
          ((keep 12 (by decide) (by decide) (by decide)).trans stride)) (bound.trans_lt fit)
      refine ⟨_,run.seq move.within,⟨?_,?_⟩,rfl,(regs 13 (by decide) (by decide)).trans fin,
        ?_,chunk,fun j hj gj => mem j (by omega) hj⟩
      · intro i ht ne diff
        exact (Function.update_of_ne diff _ _).trans ((regs i ht ne).trans (keep i ht ne diff))
      · exact fun i => (mem _ (by omega) (by omega)).trans (ids i)
      rw [← Nat.add_assoc]
      exact next)
    fit (by rw [size]; omega) (by rw [Record.cells_length _ len]) (.inr (by rw [size]; omega))
    ⟨fun _ _ _ _ => rfl,input⟩ keys stop dest data
  rw [Record.sum_fixed] at go
  rw [size] at fr
  exact ⟨t,go,out,inv.1,fun j hj gj => fr j gj hj⟩

end MatrixAlgorithms.Indexed.Levels
