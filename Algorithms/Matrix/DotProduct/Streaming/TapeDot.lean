import Algorithms.Matrix.DotProduct.Streaming.Transitions

/-! The stream is the read-only input. On halt the two signed
accumulators are available on work tapes 2 and 3. -/
namespace BitComplexity.Bit
open Turing Stack
noncomputable section

theorem initial (l : Stream) :
    Cfg.init (k := 6) tm.q₀ l = (snap (.ready l [] [])).place l := by
  change Cfg.init (k := 6) (Sum.inl .ready : Control 6 Symbol Stage) _ = _
  rw [Stack.init]
  unfold snap pack Snapshot.place
  have one : cursor l l = 1 := by ext; simp [cursor]
  simp only [one]
  congr 1
  funext i
  fin_cases i <;> rfl

def Computes (l : Stream) (p q : Bits) (k : ℕ) :=
  tm.runFrom (Cfg.init tm.q₀ l) k = (snap (.halt p q)).place l

theorem halted {l : Stream} {p q : Bits} {k : ℕ} (h : Computes l p q k) :
    let t := tm.runFrom (Cfg.init tm.q₀ l) k
    t.Halted ∧ t.workTapes 2 = cells (p.map Symbol.digit) ∧
      t.workTapes 3 = cells (q.map Symbol.digit) := by
  unfold Computes at h
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

theorem tapeDot {n b : ℕ} {x y : Fin n → ℤ} (hx : IntegerDot.Small x b)
    (hy : IntegerDot.Small y b) :
    ∃ u v k, k ≤ 146*scale n b ∧ Computes (stream (pairs x y)) u v k ∧
      answer u v = IntegerDot.dot x y := by
  obtain ⟨u,v,⟨k,l,e⟩,out⟩ := paired hx hy
  refine ⟨u,v,2*k,by omega,?_,out⟩
  unfold Computes
  rw [initial]
  exact simulate (List.suffix_refl _) e

end
end BitComplexity.Bit
