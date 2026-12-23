import Applications.Discrepancy.Direction.Theory.Unique
import Applications.Discrepancy.Projection.Columns.Work

/-! The rational lift of the ordered data is unique. Every such
lift gives the two real velocities, with the original tie breaking. -/
namespace MatrixDiscrepancy
open Matrix RationalProjector RowSelect RowSelect.RAM RowSelect.RAM.Columns
open Cslib.GenericRAM
noncomputable section

variable {ι κ δ γ : Type} [Fintype ι] [Fintype κ] [Fintype δ]
    {n d r p b m : ℕ}

namespace RationalProjector

def DirectionCall (e : Fin (Fintype.card ι) ≃ ι) (f : Fin (Fintype.card κ) ≃ κ)
    (J : Matrix ι κ ℝ) (d : κ → ℝ) (E : Matrix κ κ ℝ) (u : κ → ℝ) (budget : ℕ) : Prop :=
  let rows := Fintype.card ι
  let cols := Fintype.card κ
  ∃ (A : Matrix (Fin rows) (Fin cols) ℚ) (l : Fin cols → ℚ)
    (R : Matrix (Fin cols) (Fin cols) ℚ) (i : Fin cols) (v : Fin cols → ℚ),
    A.map (Rat.castHom ℝ) = J.submatrix e f ∧
    (∀ j, (l j : ℝ) = d (f j)) ∧ R.map (Rat.castHom ℝ) = E.submatrix f f ∧
    scanColumns A l R = (some (i,v),i.val+1) ∧ (∀ j, (v j : ℝ) = u (f j)) ∧
    ∀ w, Cslib.WordRAM.logWidth 12 (size rows cols) ≤ w →
      ∃ t, ExecutesSlice w (RowSelect.RAM.Columns.program.program 41)
        (.initList (.inl 0) (RowSelect.RAM.Columns.input.encode ⟨⟨rows,cols,A,l⟩,R⟩))
        (encoding.encode (i.val+1,true,List.ofFn v)) t ∧ t ≤ budget

theorem Scanned.call {e : Fin (Fintype.card ι) ≃ ι} {f : Fin (Fintype.card κ) ≃ κ}
    {J : Matrix ι κ ℝ} {d : κ → ℝ} {E : Matrix κ κ ℝ} {u : κ → ℝ}
    (h : Scanned e f J d E u) (le : 700*(size (Fintype.card ι) (Fintype.card κ)+1) ≤ b) :
    DirectionCall e f J d E u b := by
  obtain ⟨A,l,R,i,v,hA,hl,hR,eq,_,hv⟩ := h.2
  refine ⟨A,l,R,i,v,hA,hl,hR,eq,hv,fun w hw => ?_⟩
  let x : Problem := ⟨⟨_,_,A,l⟩,R⟩
  have val : result x = (i.val+1,true,List.ofFn v) := by
    unfold result
    change pack (scanColumns A l R).2 (scanColumns A l R).1 = _
    rw [eq]; rfl
  obtain ⟨t,run,le'⟩ := RowSelect.RAM.Columns.execute x hw
  rw [val] at run
  exact ⟨_,run,le'.trans ((RowSelect.RAM.Columns.bound x).trans le)⟩

end RationalProjector

def scanBudget (b : ℕ) := 700*(size b (b+b)+1)

theorem scanBudget_le (b : ℕ) : scanBudget b ≤ 11900*(b+1)^4 := by
  unfold scanBudget size units
  ring_nf
  omega

end
end MatrixDiscrepancy
