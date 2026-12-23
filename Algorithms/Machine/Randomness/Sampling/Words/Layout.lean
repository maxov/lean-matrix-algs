module

public import Algorithms.Machine.Randomness.Sampling.Words.Client

/-! Row-major views of a random buffer. The same equivalence identifies
the law of the whole table and the address read for each entry. -/

@[expose] public section
noncomputable section
namespace RAMLib.Words
open Cslib
variable {α ι : Type} {n b p w : ℕ}

abbrev Layout (n b : ℕ) (α : Type) := Buffer n b ≃ α

namespace Layout

def bits (e : ι ≃ Fin n) : Layout n 1 (ι → Bool) :=
  Equiv.arrowCongr e.symm finTwoEquiv

def rows (m : ℕ) (L : Layout n b α) : Layout (m*n) b (Fin m → α) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.curry _ _ _)).trans (Equiv.arrowCongr (Equiv.refl _) L)

theorem rows_apply (m : ℕ) (L : Layout n b α) (x : Buffer (m*n) b) (i : Fin m) :
    rows m L x i = L (fun j => x (finProdFinEquiv (i,j))) := rfl

/-- Two adjacent buffers, with separately typed views and a common word width. -/
def append {m : ℕ} {β : Type} (L : Layout n b α) (K : Layout m b β) :
    Layout (n+m) b (α × β) :=
  ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodCongr L K)

theorem append_apply {m : ℕ} {β : Type} (L : Layout n b α) (K : Layout m b β)
    (x : Buffer (n+m) b) :
    append L K x = (L (fun i => x (Fin.castAdd m i)), K (fun j => x (Fin.natAdd n j))) := rfl

theorem law [Fintype α] (L : Layout n b α) (s : Source)
    (fit : WordRAM.Fits w (p+n)) (wide : WordRAM.Fits w (2^b)) (f : α → ℝ) :
    (run s w p n b).expectReal (fun cfg => f (L (observe p n b cfg))) =
      Random.mean f := by
  rw [payoff s fit wide (fun x => f (L x))]
  exact Random.mean_equiv L fun _ => rfl

/-- One fair query per cell. Using the word source at width one
avoids the bit-packing loop. The budget includes halt. -/
theorem coins [Fintype α] (L : Layout n 1 α)
    (fit : WordRAM.Fits w (p+n)) (wide : WordRAM.Fits w 2)
    {P : α → Prop} {δ : ℝ} (good : Random.mean (fun x => miss (P x)) ≤ δ) :
    time .word n 1 = 6*n+3 ∧
    (run .word w p n 1).IsQueryBounded n ∧
    OracleComp.QueriesSatisfy (· = 1) (run .word w p n 1) ∧
    (∀ cfg ∈ (run .word w p n 1).support,
      ∃ t, cfg = .halted 0 t ∧ Written p n 1 (start p n 1) t) ∧
    (run .word w p n 1).expectReal (fun cfg => miss (P (L (observe p n 1 cfg)))) ≤ δ := by
  obtain ⟨q,a,h,_⟩ := supply .word fit (b := 1) wide
  refine ⟨rfl,by simpa only [queries,calls,one_mul] using q,a,h,?_⟩
  rw [law L .word fit wide (fun x => miss (P x))]
  exact good

end Layout
end RAMLib.Words
