import Algorithms.Laplacian.Sampling.Clique.Emit

namespace GraphAlgorithms.Elim.Clique
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n w r c v : ℕ} {a : Star n} {s d : D}

def emit : Block :=
  .seq (.op (.const 3 (.word 0))) (.loop (belowLength 3 2) (.seq compute output))

structure Prefix (a : Star n) (s : D) (r c v i : ℕ) (d : D) : Prop where
  keep : Kept s d
  idx : d.regs 3 = .inl i
  left : ∀ j : Fin a.input.n, d.mem (r+j.val) =
    .inl (if j.val < i then (a.edge j).a.val else (a.input.pairs j).1.val)
  right : ∀ j : Fin a.input.n, d.mem (c+j.val) =
    .inl (if j.val < i then (a.edge j).b.val else (a.input.pairs j).2.val)
  weight : ∀ j : Fin a.input.n, j.val < i → d.mem (v+j.val) = .inr (a.edge j).w
  rest : ∀ k, (k < r ∨ r+i ≤ k) → (k < c ∨ c+i ≤ k) → (k < v ∨ v+i ≤ k) → d.mem k = s.mem k

theorem advance (h : Header a r c v s) (hr : r+a.input.n ≤ c) (hc : c+a.input.n ≤ v)
    (fit : v+a.input.n < 2^w) (wide : n ≤ 2^w) (i : ℕ) (z : Prefix a s r c v i d)
    (hi : i < a.input.n) :
    ∃ t, Exec w (.seq compute output) d t 22 ∧ Prefix a s r c v (i+1) t := by
  let j : Fin a.input.n := ⟨i,hi⟩
  have hd : Header a r c v d :=
    ⟨⟨(z.keep 1 (by decide)).trans h.one,(z.keep 2 (by decide)).trans h.len⟩,
     (z.keep 6 (by decide)).trans h.left,(z.keep 4 (by decide)).trans h.right,
     (z.keep 7 (by decide)).trans h.dest,
     h.data.keep (z.keep 15 (by decide)) (z.keep 16 (by decide)) (p := r) (k := v+i-r)
       (fun k hk => z.rest k (by omega) (by omega) (by omega)) le_rfl le_rfl⟩
  have l := z.left j
  have b := z.right j
  rw [ite_eq_right (by simp [j])] at l b
  obtain ⟨t,run,keep,cur,eq⟩ := step hd hr hc fit wide j z.idx l b
  have saved (k : ℕ) (a₁ : k ≠ r+i) (a₂ : k ≠ c+i) (a₃ : k ≠ v+i) : t.mem k = d.mem k := by
    rw [eq,put,Function.update_of_ne a₃,Function.update_of_ne a₂,Function.update_of_ne a₁]
  refine ⟨_,run,fun k hk => (keep k hk).trans (z.keep k hk),cur,?_,?_,?_,?_⟩
  · intro k
    by_cases e : k = j
    · subst k
      rw [eq,put,Function.update_of_ne (by omega : r+j.val ≠ v+j.val),
        Function.update_of_ne (by omega : r+j.val ≠ c+j.val),Function.update_self,
        ite_eq_left (show j.val < i+1 from Nat.lt_succ_self i)]
    have ne : k.val ≠ i := fun x => e (Fin.ext x)
    rw [saved _ (by omega) (by omega) (by omega),z.left]
    split_ifs <;> first | rfl | omega
  · intro k
    by_cases e : k = j
    · subst k
      rw [eq,put,Function.update_of_ne (by omega : c+j.val ≠ v+j.val),Function.update_self,
        ite_eq_left (show j.val < i+1 from Nat.lt_succ_self i)]
    have ne : k.val ≠ i := fun x => e (Fin.ext x)
    rw [saved _ (by omega) (by omega) (by omega),z.right]
    split_ifs <;> first | rfl | omega
  · intro k hk
    by_cases e : k = j
    · subst k; rw [eq,put,Function.update_self]
    have ne : k.val ≠ i := fun x => e (Fin.ext x)
    exact (saved _ (by omega) (by omega) (by omega)).trans (z.weight k (by omega))
  intro k x y u
  exact (saved _ (by omega) (by omega) (by omega)).trans
    (z.rest k (by omega) (by omega) (by omega))

theorem emit_spec (h : Header a r c v s) (hr : r+a.input.n ≤ c) (hc : c+a.input.n ≤ v)
    (fit : v+a.input.n < 2^w) (wide : n ≤ 2^w)
    (left : Indices s r (a.input.pick false)) (right : Indices s c (a.input.pick true)) :
    ∃ t, Exec w emit s t (24*a.input.n+3) ∧ COO.Arrays t r c v a.result.coords ∧ Kept s t ∧
      ∀ k, (k < r ∨ r+a.input.n ≤ k) → (k < c ∨ c+a.input.n ≤ k) →
        (k < v ∨ v+a.input.n ≤ k) → t.mem k = s.mem k := by
  have init : Prefix a s r c v 0 (s.set 3 (.inl 0)) := by
    refine ⟨?_,rfl,?_,?_,fun _ hi => by omega,fun _ _ _ _ => rfl⟩
    · intro i hi
      exact Function.update_of_ne (show i ≠ 3 by rintro rfl; revert hi; decide) _ _
    · intro j
      rw [ite_eq_right (by omega)]
      exact left j
    intro j
    rw [ite_eq_right (by omega)]
    exact right j
  obtain ⟨t,loop,z⟩ := scanExact 3 2 (by omega : a.input.n < 2^w) (Prefix a s r c v)
    (fun _ _ hd => ⟨hd.idx,(hd.keep 2 (by decide)).trans h.len⟩) init
    (fun i _ hd hi => advance h hr hc fit wide i hd hi)
  rw [show 24*a.input.n+3 = 1+(a.input.n*(22+2)+2) by omega]
  refine ⟨_,(exec_word (Nat.two_pow_pos w)).seq loop,⟨?_,?_,fun j => z.weight j j.isLt⟩,
    z.keep,z.rest⟩
  · intro j
    rw [z.left,ite_eq_left j.isLt]
    rfl
  intro j
  rw [z.right,ite_eq_left j.isLt]
  rfl

end
end GraphAlgorithms.Elim.Clique
