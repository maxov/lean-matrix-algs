import Applications.Cut.Uniform.SparseTests.Owners.Mask

/-! Reuse the space occupied by the scores for the incumbent mask.
The minimum score has already been copied to register 19. -/
noncomputable section
namespace UniformCut.SparseTests.Owners
open Sides MatrixAlgorithms RAMLib RAMLib.Algebraic Cslib.GenericRAM
open Cslib.GenericRAM.Algebraic
variable {a : Input} {u : Vec a.m} {s : D} {w v : ℕ}
    {test : Fin a.q → Side ℝ (List.finRange a.n)} {is : List (Fin a.q)} {ls : List (Fin a.k)}
local notation "B" => limit a.n a.m a.k

def choose (n m k v : ℕ) : Block :=
  .seq (selectTest n m k v) (mask n m k (limit n m k))

def chooseTime (n m k : ℕ) := budget n m k + (4*n+k*n*13+15)

def Indicator (a : Input) (test : Fin a.q → Side ℝ (List.finRange a.n)) (s : D) :=
  ∀ i, s.regs 8 = .inl i.val →
    Holds s (limit a.n a.m a.k) (GraphAlgorithms.Cut.indicator (test i).val.toFinset)

theorem reserve (n m k : ℕ) (pos : 0 < k) :
    limit n m k+n ≤ ceiling n m k := by
  have h := Nat.mul_le_mul_right n pos
  unfold ceiling
  omega

theorem choose_spec (h : Packed w a s) (data : Holds s v u)
    (lay : Layout (List.finRange a.n) is test ls a.labels)
    (safe : ceiling a.n a.m a.k ≤ v) (top : v+a.m < 2^w) (dim : a.n < 2^w)
    (small : a.q ≤ a.k*a.n) (ne : 0 < a.q) :
    ∃ t, ExecWithin w (choose a.n a.m a.k v) s t (chooseTime a.n a.m a.k) ∧
      Packed w a t ∧ Selected a u t ∧ Indicator a test t ∧ real.validMove w (t.regs 8) = true ∧
      ∀ j, ceiling a.n a.m a.k ≤ j → t.mem j = s.mem j := by
  have pos := fun i => (balances_eq lay i).symm ▸ bal_pos (test i)
  obtain ⟨d,run,packed,⟨_,idx,score⟩,valid,rest⟩ :=
    selectTest_spec h data safe top dim small pos ne
  let i := Order.firstMin (expansions a u) ne
  have space := reserve a.n a.m a.k (Nat.pos_of_mul_pos_right (ne.trans_le small))
  have fit : a.q < 2^w := by unfold ceiling at safe; omega
  have low : start a.n a.m a.k ≤ B := by unfold limit columns; omega
  obtain ⟨t,write,out,key,num,ptr,keep⟩ := mask_spec lay i idx packed.table.labels fit low
    (by omega)
  refine ⟨_,run.seq write.within,packed.keep num ptr (fun j hj => keep j (.inl hj)),
    ⟨ne,key.trans idx,(Frame.saved write.within 19 (by rfl)).trans score⟩,?_,
    by rw [key]; exact valid,fun j hj => (keep j (by omega)).trans (rest j hj)⟩
  intro j hj
  have eq : j = i := Fin.ext (Sum.inl.inj (hj.symm.trans (key.trans idx)))
  exact eq.symm ▸ out

end UniformCut.SparseTests.Owners
