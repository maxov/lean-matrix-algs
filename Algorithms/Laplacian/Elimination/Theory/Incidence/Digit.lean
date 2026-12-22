import Algorithms.Laplacian.Elimination.Theory.Incidence.Supply

/-! One exact ticket in radix M. The leading digit is a word and the
fractional part is a field element. M is the static row capacity, so
the representation is independent of the weights and elimination path. -/
namespace GraphAlgorithms.Elim.Incidence
noncomputable section
variable (M : ℕ) (u : Ticket)

def digit := ⌊u.val * M⌋₊
def fraction : Ticket :=
  ⟨u.val * M - digit M u,sub_nonneg.mpr (Nat.floor_le (mul_nonneg u.property.1
    (Nat.cast_nonneg M))),by unfold digit; linarith only [Nat.lt_floor_add_one (u.val * M)]⟩

theorem digit_lt (pos : 0 < M) : digit M u < M :=
  (Nat.floor_lt (mul_nonneg u.property.1 (Nat.cast_nonneg M))).mpr
    (mul_lt_of_lt_one_left (by positivity) u.property.2)

theorem decode (pos : 0 < M) :
    ((digit M u:ℝ) + (fraction M u).val) / M = u.val := by
  rw [div_eq_iff (by positivity : (M:ℝ) ≠ 0)]
  unfold fraction
  dsimp only
  ring

theorem digit_equiv (pos : 0 < M) : ∃ e : Ticket ≃ Fin M × Ticket,
    ∀ x, (e x).1.val = digit M x ∧ (e x).2 = fraction M x := by
  let f (t : Ticket) : Fin M × Ticket := (⟨_,digit_lt M t pos⟩, fraction M t)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,fun _ => ⟨rfl,rfl⟩⟩
  · intro a b h
    have eq := congrArg (fun x : Fin M × Ticket => ((x.1.val:ℝ) + x.2.val) / M) h
    exact Subtype.ext ((decode M a pos).symm.trans (eq.trans (decode M b pos)))
  rintro ⟨i,v⟩
  have hp : 0 < (M:ℝ) := by positivity
  have lo := v.property.1
  have hi := v.property.2
  let x : Ticket := ⟨(i.val+v.val) / M,by positivity,(div_lt_one hp).mpr
    ((add_lt_add_right hi _).trans_le (by exact_mod_cast i.isLt))⟩
  have eq : x.val * M = (i.val:ℝ) + v.val := div_mul_cancel₀ _ hp.ne'
  have word : digit M x = i.val := by
    rw [digit,eq,Nat.floor_eq_iff (by positivity)]
    exact ⟨le_add_of_nonneg_right lo,by linarith⟩
  refine ⟨x,Prod.ext (Fin.ext word) (Subtype.ext ?_)⟩
  change x.val * M - digit M x = v.val
  rw [eq,word,add_sub_cancel_left]

def bucket (n : ℕ) := ⌊u.val * n⌋₊

theorem bucket_step {n : ℕ} (hn : 0 < n) (le : n ≤ M) :
    let a := digit M u * n / M
    bucket u n = if u.val * n < ((a+1 : ℕ):ℝ) then a else a+1 := by
  let a := digit M u * n / M
  have pos := hn.trans_le le
  have hp : 0 < (M:ℝ) := by positivity
  have nn := mul_nonneg u.property.1 (Nat.cast_nonneg M)
  have lo : (a:ℝ)*M ≤ (digit M u:ℝ)*n := by exact_mod_cast Nat.div_mul_le_self (digit M u * n) M
  have hi : (digit M u:ℝ)*n < (a:ℝ)*M + M := by
    exact_mod_cast Nat.lt_div_mul_add (a := digit M u * n) pos
  have below : (a:ℝ) ≤ u.val*n := by
    apply (mul_le_mul_iff_left₀ hp).mp
    exact lo.trans ((mul_le_mul_of_nonneg_right (Nat.floor_le nn) (Nat.cast_nonneg n)).trans_eq
      (by ring))
  have above : u.val*n < (a:ℝ)+1+1 := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    have h : u.val*M*n < ((digit M u:ℝ)+1)*n :=
      mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by positivity)
    linarith only [h,hi,(show (n:ℝ) ≤ M by exact_mod_cast le)]
  change ⌊u.val*n⌋₊ = if u.val*n < ((a+1:ℕ):ℝ) then a else a+1
  have z := mul_nonneg u.property.1 (Nat.cast_nonneg n)
  push_cast
  split
  · exact (Nat.floor_eq_iff z).mpr ⟨below,by assumption⟩
  rw [Nat.floor_eq_iff z,Nat.cast_add,Nat.cast_one]
  exact ⟨by linarith,above⟩

end
end GraphAlgorithms.Elim.Incidence
