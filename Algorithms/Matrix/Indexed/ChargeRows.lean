import Algorithms.Machine.Memory.Protected
import Algorithms.Matrix.Vector.Update
import Algorithms.Matrix.Indexed.SumRows

/-! Write a separate boundary charge for each listed row. The scan
uses the same adjacency traversal as the aggregate boundary sum. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Boundary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {V I : Type} {m n p w a j r : ℕ} {s : D} {e : V ≃ Fin m}
    {owner : V → Option (Fin n)} {q : Buckets V I} {other : I → V} {wt : I → ℝ}

def chargeRow : Block :=
  .seq (.op (.const 8 (.rational 0))) (.seq readRow (Record.emit 6 1 [8]))

def chargeRows : Block := .loop (belowLength 3 7) chargeRow

theorem chargeRows_spec
    (room : p+m ≤ 2^w) (fit : n < 2^w) (xs : List V)
    (src : OutputsSlice s.mem j (Stable.keys e xs)) (ptr : s.regs 3 = .inl j)
    (stop : s.regs 7 = .inl (j+xs.length)) (dest : s.regs 6 = .inl r)
    (sep : j+xs.length ≤ r) (endAt : r+xs.length < 2^w)
    (stable : ∀ d : D, (∀ i : Reg, i ∈ ([0,1,5,9] : List Reg) → d.regs i = s.regs i) →
      (∀ i < r, d.mem i = s.mem i) → Sources e owner a p q other wt w d) :
    ∃ t, ExecWithin w chargeRows s t ((xs.map (fun x => (q x).length*13+13)).sum+2) ∧
      OutputsSlice t.mem r (xs.map fun x => .inr (rowCharge q other wt owner x)) ∧
      Kernel.Outside s t r xs.length := by
  let write (x : V) : Cells := [.inr (rowCharge q other wt owner x)]
  let P (d : D) := (∀ i ∈ ([0,1,5,9] : List Reg), d.regs i = s.regs i) ∧
    ∀ i < r, d.mem i = s.mem i
  have len : (xs.flatMap write).length = xs.length := by
    rw [Record.cells_length (n := 1) _ (fun _ => rfl),Nat.mul_one]
  obtain ⟨t,go,_,_,_,_,out,rest⟩ := Record.transformCost_spec (body := chargeRow)
    (src := 3) (last := 7) (dst := 6) (xs := xs) (p := j) (q := r)
    (fun x => (q x).length*13+11) (Stable.cell e) write (fun _ => Nat.zero_lt_succ _) P (by
      rintro x _ i u d ⟨regs,mem⟩ cur fin dst low bound space _ cell
      have zero := exec_zero (s := d) (dst := 8) (w := w)
      have tbl := (stable d regs mem).keep (t := d.set 8 (.inr 0)) rfl rfl rfl rfl rfl
      obtain ⟨v,read,next,total,after,same⟩ := tbl.readRow_spec (x := x) (j := i)
        (z := 0) room fit cur rfl (by change i+1 ≤ _ at bound; omega) cell
      rw [zero_add] at total
      obtain ⟨z,emit,pos,row,_,fr⟩ := Record.emit_spec (w := w) [8]
        ((Frame.saved read 6 (by decide)).trans dst) after.one (by decide) (by decide) space
        (vs := write x) (by simp [write,total]) (by simp [write,Record.Valid,admissible])
      have run : ExecWithin w chargeRow d z ((q x).length*13+11) :=
        (zero.within.seq (read.seq emit.within)).mono (by simp; omega)
      have keep (k) (hk : k < u ∨ u+(write x).length ≤ k) : z.mem k = d.mem k :=
        (fr k hk).trans (congrFun same k)
      exact ⟨z,run,⟨fun k hk => (Frame.savedList run _ (by decide) k hk).trans (regs k hk),
        fun k hk => (keep k (by omega)).trans (mem k hk)⟩,
        (Frame.saved emit.within 3 (by decide)).trans next,(Frame.saved run 7 (by decide)).trans fin,
        pos,row.slice,keep⟩)
    (by omega) (by rw [len]; exact endAt) (congrArg (j+·) (Stable.keys_length e xs))
    (.inl sep) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ ptr stop dest src
  rw [len] at rest
  unfold write at out
  rw [← List.map_eq_flatMap] at out
  exact ⟨t,go,out,rest⟩

end MatrixAlgorithms.Indexed.Boundary
