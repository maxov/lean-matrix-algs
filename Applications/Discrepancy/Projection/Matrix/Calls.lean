import Applications.Discrepancy.Projection.Basis.Start

/-! Set up calls to the dense kernels using pointers and dimensions
from the high registers. The lower bank is reusable after each call. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin n) (Fin k) ℚ}
    {v : Fin d → ℚ}

def High (s t : X) := ∀ r : Fin 48, 24 ≤ r → t.regs r = s.regs r

theorem High.trans (f : High s a) (g : High a t) : High s t :=
  fun r hr => (g r hr).trans (f r hr)

def multiply (l r p m n k : Fin 48) : Prog :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.copy 5 l)) <|
  .seq (.op (.copy 6 r)) <| .seq (.op (.copy 4 p)) <| .seq (.op (.copy 14 m)) <|
  .seq (.op (.copy 12 n)) <| .seq (.op (.copy 17 k)) (lift MatrixAlgorithms.Rational.product)

def mulCost (m n k : ℕ) := 7+MatrixAlgorithms.Rational.productTime m n k

theorem multiply_spec {l₁ l₂ dest outer mid inner : Fin 48}
    (fixed : 24 ≤ l₁ ∧ 24 ≤ l₂ ∧ 24 ≤ dest ∧ 24 ≤ outer ∧ 24 ≤ mid ∧ 24 ≤ inner)
    (left : s.regs l₁ = .inl p) (right : s.regs l₂ = .inl q) (dst : s.regs dest = .inl r)
    (rows : s.regs outer = .inl m) (width : s.regs mid = .inl n) (cols : s.regs inner = .inl k)
    (a : ArrayAt s w p (flat A)) (b : ArrayAt s w q (flat B))
    (hm : m < 2^w) (hn : n < 2^w) (hk : k < 2^w) (hp : p+m*n ≤ r) (hq : q+n*k ≤ r)
    (room : r+m*k < 2^w) (fit : m*k*n < 2^w) (unit : 1 < 2^w) :
    ∃ t, Exec w (multiply l₁ l₂ dest outer mid inner) s t (mulCost m n k) ∧
      High s t ∧ ArrayAt t w r (flat (A*B)) ∧ UnchangedOutside s t r (m*k) := by
  let x₁ := s.set 1 (.inl 1)
  let x₂ := x₁.set 5 (.inl p)
  let x₃ := x₂.set 6 (.inl q)
  let x₄ := x₃.set 4 (.inl r)
  let x₅ := x₄.set 14 (.inl m)
  let x₆ := x₅.set 12 (.inl n)
  let x := x₆.set 17 (.inl k)
  have keep {i : Fin 48} {y : X} (hi : i < 24) (f : High s y) (j : ℕ) :
      High s (y.set i (.inl j)) :=
    fun l hl => (Function.update_of_ne (by omega : l ≠ i) _ _).trans (f l hl)
  have h₁ : High s x₁ := keep (by decide) (fun _ _ => rfl) _
  have h₂ : High s x₂ := keep (by decide) h₁ _
  have h₃ : High s x₃ := keep (by decide) h₂ _
  have h₄ : High s x₄ := keep (by decide) h₃ _
  have h₅ : High s x₅ := keep (by decide) h₄ _
  have h₆ : High s x₆ := keep (by decide) h₅ _
  have h : High s x := keep (by decide) h₆ _
  obtain ⟨v,run,out,rest⟩ := MatrixAlgorithms.Rational.product_call (s := view x)
    (A := A) (B := B) rfl rfl rfl rfl rfl rfl rfl
    ⟨a.fit,a.cell⟩ ⟨b.fit,b.cell⟩ hm hn hk hp hq room fit
  obtain ⟨hl,hr,hd,ho,hw,hi⟩ := fixed
  rw [mulCost,show 7 = 1+(1+(1+(1+(1+(1+1))))) by decide]
  simp only [Nat.add_assoc]
  exact ⟨_,(exec_word unit).seq <|
    (exec_copy ((h₁ _ hl).trans left) ((Nat.le_add_right ..).trans_lt a.fit)).seq <|
    (exec_copy ((h₂ _ hr).trans right) ((Nat.le_add_right ..).trans_lt b.fit)).seq <|
    (exec_copy ((h₃ _ hd).trans dst) (by omega)).seq <|
    (exec_copy ((h₄ _ ho).trans rows) hm).seq <|
    (exec_copy ((h₅ _ hw).trans width) hn).seq <|
    (exec_copy ((h₆ _ hi).trans cols) hk).seq (Registers.exec bank run),
    h.trans (high x v),⟨out.fit,out.cell⟩,rest⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
