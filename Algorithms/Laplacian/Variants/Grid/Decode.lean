import Algorithms.Laplacian.Variants.Grid.Layout

/-! Five passes over the compact raw supply. The first handles pivots.
The other four handle leading digits and remainders for both lanes. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {R M d w n : ℕ} {x : Arena (n+1) M} {s t : D} {z : ℕ → Fin R}

def raw (x : Arena (n+1) M) (z : ℕ → Fin R) (d : ℕ) (s : D) :=
  ∀ j, j < n+1+2*d → s.mem (x.pool+j) = .inl (z j).val

def reset : Block :=
  .seq (.op (.alu .wordSub 8 ![15,1])) (storeAt 0 9 8 0)

theorem reset_spec (h : Plan x d R s) (fit : x.high < 2^w) :
    ∃ t, Exec w reset s t 3 ∧ t.regs 0 = .inl 0 ∧
      t.mem (cursor x) = .inl 0 ∧ (∀ i, i ≠ cursor x → t.mem i = s.mem i) := by
  have eq := x.layout
  have a : cursor x+1 = x.u := by unfold cursor; omega
  refine ⟨_,thenDo 2 (back (i := cursor x) (j := 1) (by rw [a]; exact h.u) h.one (by omega))
    (exec_storeWordAt (a := cursor x) (i := 0) (j := 0) rfl (by exact h.zero)
      (by omega) (by decide) (by exact h.zero) (Nat.two_pow_pos w)),h.zero,?_,?_⟩
  · exact Function.update_self _ _ _
  exact fun _ hi => Function.update_of_ne hi _ _

def decode : Block :=
  .seq (column false 17 12 23 1 1) <|
  .seq (column true 18 13 22 19 21) <|
  .seq (column true 20 14 22 19 21) <|
  .seq (column false 18 15 22 19 21) <|
  .seq (column false 20 16 22 19 21) reset

theorem point_value (z : Fin R) : value false 1 z = .inr (Random.point z) := by
  simp [value,low_eq,Nat.mod_eq_of_lt z.isLt,Random.point]

theorem decode_spec (h : Plan x d R s) (ptr : s.regs 12 = .inl x.tickets)
    (input : raw x z d s) (space : second x + (n+1)*M = x.tickets)
    (cap : d ≤ (n+1)*M) (fit : x.high < 2^w) (room : x.pool+(n+1)+1+2*d < 2^w)
    (wide : R < 2^w) (mul : R*M < 2^w) :
    ∃ t, Exec w decode s t (43+13*(n+1)+46*d) ∧ t.regs 0 = .inl 0 ∧
      Source x z d 0 t ∧ (∀ i, i < first x → t.mem i = s.mem i) := by
  have eq := x.layout
  have col : first x + (n+1)*M = second x := rfl
  let L (i : Fin d) := left (n+1) z i.val
  let V (i : Fin d) := right (n+1) z i.val
  have loc : locations x.pool 1 (fun i : Fin (n+1) => z i.val) s := by
    intro i
    rw [one_mul]
    exact input _ (by omega)
  have a (y : D) (same : ∀ i, x.pool ≤ i → y.mem i = s.mem i) :
      locations (x.pool+(n+1)) 2 L y := by
    intro j
    rw [same _ (by omega),add_assoc]
    exact input _ (by omega)
  have b (y : D) (same : ∀ i, x.pool ≤ i → y.mem i = s.mem i) :
      locations (x.pool+(n+1)+1) 2 V y := by
    intro j
    rw [same _ (by omega),show x.pool+(n+1)+1+2*j.val =
      x.pool+(n+1+2*j.val+1) by omega]
    exact input _ (by omega)
  obtain ⟨s₀,r₀,k₀,m₀,picks⟩ := column_spec false _ (by decide) h.one h.alphabet
    h.pivots ptr h.size h.one h.one loc (by omega) (by omega) (by omega) wide (by omega)
    (by simpa using wide)
  have h₀ := h.keep k₀
  have v₀ (i) (hi : x.pool ≤ i) := m₀ i (.inr (by omega))
  obtain ⟨s₁,r₁,k₁,m₁,firsts⟩ := column_spec true L (by decide) h₀.one h₀.alphabet
    h₀.left h₀.a h₀.len h₀.scale h₀.stride (a _ v₀) (by omega) (by omega) (by omega) wide (by omega) mul
  have h₁ := h₀.keep k₁
  have v₁ (i) (hi : x.pool ≤ i) := (m₁ i (.inr (by omega))).trans (v₀ i hi)
  obtain ⟨s₂,r₂,k₂,m₂,seconds⟩ := column_spec true V (by decide) h₁.one h₁.alphabet
    h₁.right h₁.b h₁.len h₁.scale h₁.stride (b _ v₁) (by omega) room (by omega) wide (by omega) mul
  have h₂ := h₁.keep k₂
  have v₂ (i) (hi : x.pool ≤ i) := (m₂ i (.inr (by omega))).trans (v₁ i hi)
  obtain ⟨s₃,r₃,k₃,m₃,thirds⟩ := column_spec false L (by decide) h₂.one h₂.alphabet
    h₂.left h₂.u h₂.len h₂.scale h₂.stride (a _ v₂) (by omega) (by omega) (by omega) wide (by omega) mul
  have h₃ := h₂.keep k₃
  have v₃ (i) (hi : x.pool ≤ i) := (m₃ i (.inr (by omega))).trans (v₂ i hi)
  obtain ⟨s₄,r₄,k₄,m₄,lasts⟩ := column_spec false V (by decide) h₃.one h₃.alphabet
    h₃.right h₃.v h₃.len h₃.scale h₃.stride (b _ v₃) (by omega) room (by omega) wide (by omega) mul
  obtain ⟨t,done,zero,pos,mt⟩ := reset_spec (h₃.keep k₄) fit
  have time : 43+13*(n+1)+46*d = columnTime false (n+1) +
      (columnTime true d + (columnTime true d + (columnTime false d + (columnTime false d + 3)))) := by
    simp only [columnTime,ticks,Bool.false_eq_true,↓reduceIte]; omega
  rw [time]
  unfold cursor at mt
  refine ⟨t,r₀.seq (r₁.seq (r₂.seq (r₃.seq (r₄.seq done)))),zero,⟨⟨space,cap,?_,?_,?_,?_⟩,?_,pos⟩,?_⟩
  · intro j hj
    rw [mt _ (by omega),m₄ _ (by omega),m₃ _ (by omega),m₂ _ (by omega)]
    exact firsts ⟨j,hj⟩
  · intro j hj
    rw [mt _ (by omega),m₄ _ (by omega),m₃ _ (by omega)]
    exact seconds ⟨j,hj⟩
  · intro j hj
    rw [mt _ (by omega),m₄ _ (by omega)]
    exact thirds ⟨j,hj⟩
  · intro j hj
    rw [mt _ (by omega)]
    exact lasts ⟨j,hj⟩
  · intro j hj
    rw [mt _ (by omega),m₄ _ (by omega),m₃ _ (by omega),m₂ _ (by omega),m₁ _ (by omega)]
    exact (picks ⟨j,by omega⟩).trans (point_value _)
  intro j hj
  rw [mt _ (by omega),m₄ _ (by omega),m₃ _ (by omega),m₂ _ (by omega),m₁ _ (by omega),m₀ _ (by omega)]

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream
