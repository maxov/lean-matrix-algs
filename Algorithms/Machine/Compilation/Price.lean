import Algorithms.Machine.Compilation.Basic

namespace BitComplexity.Wire

/-- Static upper envelope for compiled arrows. Its argument covers the
current data length plus the work already charged. A counted loop may
run at most once per input symbol. Nested loops can make this loose. -/
def limit : Op → ℕ → ℕ
  | .seq p q,n => limit q (limit p n)
  | .branch p q,n => max (limit p (n+2)) (limit q (n+2))
  | .loop p,n => (fun u => limit p (u+2))^[n] n + 2
  | .skip,n => n
  | .push _,n => n+3
  | .dup _,n | .drop _,n | .swap _ _,n => 8*n+2

theorem limit_ge (p : Op) (n : ℕ) : n ≤ limit p n := by
  induction p generalizing n with
  | seq p q a b => exact (a n).trans (b _)
  | branch p q a b => exact (Nat.le_add_right n 2).trans ((a _).trans (le_max_left _ _))
  | loop p ih =>
    have aux (i : ℕ) : n ≤ (fun u => limit p (u+2))^[i] n := by
      induction i with
      | zero => exact le_rfl
      | succ i h =>
        rw [Function.iterate_succ_apply']
        exact (h.trans (Nat.le_add_right _ 2)).trans (ih _)
    exact (aux n).trans (Nat.le_add_right _ _)
  | _ => simp only [limit]; omega

structure Paid (p : Op) (d e : Word) (l : Log) : Prop where
  run : Run p d e l
  cost : ∀ k n, k+d.length ≤ n → k+ticks l+e.length ≤ limit p n

namespace Paid
variable {p q : Op} {d e f : Word} {l r : Log}

theorem skip (d : Word) : Paid .skip d d [] :=
  ⟨.skip _,by simp [ticks,limit]⟩
theorem push (b : Bool) (d : Word) : Paid (.push b) d (b::d) [0] :=
  ⟨.push _ _,by simp [ticks,limit]; intros; omega⟩
theorem drop {x w} (d) (h : Reads x w) : Paid (.drop x) (w++d) d [w.length] :=
  ⟨.drop d h,by simp [ticks,limit]; intros; omega⟩
theorem dup {x w} (d) (h : Reads x w) :
    Paid (.dup x) (w++d) (w++(w++d)) [w.length] :=
  ⟨.dup d h,by simp [ticks,limit]; intros; omega⟩
theorem swap {x y u v} (d) (a : Reads x u) (b : Reads y v) :
    Paid (.swap x y) (u++(v++d)) (v++(u++d)) [u.length+v.length] :=
  ⟨.swap d a b,by simp [ticks,limit]; intros; omega⟩

theorem seq (a : Paid p d e l) (b : Paid q e f r) : Paid (.seq p q) d f (l++r) := by
  refine ⟨.seq a.run b.run,fun k n h => ?_⟩
  simpa [ticks,limit,add_assoc] using b.cost _ _ (a.cost k n h)

theorem branch {b : Bool} (a : Paid (if b then p else q) d e l) :
    Paid (.branch p q) (b::d) e (0::l) := by
  refine ⟨.branch a.run,fun k n h => ?_⟩
  have u := a.cost (k+2) (n+2) (by simp only [List.length_cons] at h; omega)
  cases b <;> simp [ticks,limit] at * <;> omega

structure Bounded (p : Op) (d e : Word) (l : Log) (count : ℕ) : Prop where
  run : Run (.loop p) d e l
  cost : ∀ i k n, count ≤ i → k+d.length ≤ n →
    k+ticks l+e.length ≤ (fun u => limit p (u+2))^[i] n + 2

namespace Bounded
theorem stop : Bounded p (false::d) d [0] 0 := by
  refine ⟨.stop,fun i k n _ h => ?_⟩
  have g : n ≤ (fun u => limit p (u+2))^[i] n := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ((ih (Nat.zero_le _)).trans (Nat.le_add_right _ 2)).trans (limit_ge _ _)
  simp [ticks] at *
  omega

theorem loop {j} (a : Paid p d e l) (b : Bounded p e f r j) :
    Bounded p (true::d) f (0::l++r) (j+1) := by
  refine ⟨.loop a.run b.run,fun i k n le h => ?_⟩
  cases i with
  | zero => omega
  | succ i =>
    rw [Function.iterate_succ_apply]
    have g := b.cost i _ _ (by omega) (a.cost (k+2) (n+2) (by simp at h; omega))
    simp [ticks] at *
    omega

theorem paid {j} (a : Bounded p d e l j) (h : j ≤ d.length) :
    Paid (.loop p) d e l :=
  ⟨a.run,fun k n g => a.cost n k n (by omega) g⟩
end Bounded
end Paid

theorem unary_size (n : ℕ) : (encode n).length = n+1 := by
  change (unary n).length = _
  induction n <;> simp [unary, *]

theorem series_size {X : Type} [Format X] (l : List X) :
    l.length ≤ (encode l).length := by
  change _ ≤ (series l).length
  induction l <;> simp [series]
  omega

end BitComplexity.Wire
