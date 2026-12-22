import Algorithms.Laplacian.Schur.Theory.Error

/-! Each pivot contributes a column of the inverse elimination matrix.
The operations are in chronological order, while a trace lists pivots
newest first. Parallel contributions can occupy the same matrix entry. -/
namespace GraphAlgorithms.Schur
open MatrixAlgorithms (Vec)
open Matrix Finset MatrixAlgorithms.SparseFactor
noncomputable section
variable {n : ℕ} {A E : Mat n} {s : State n} {l : List (Fin n)}

def lower : List (Edit n) → Mat n
  | [] => 1
  | e :: ops => lower ops - Matrix.single e.dst e.src e.weight

def nnz (L : Mat n) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => L p.1 p.2 ≠ 0).card

def UnitLower (L : Mat n) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, L i i = 1) ∧ ∀ i j, σ i < σ j → L i j = 0

private theorem unchanged (ops : List (Edit n)) (i : Fin n)
    (h : ∀ e ∈ ops, i ≠ e.dst) (x : Vec n) :
    MatrixAlgorithms.SparseFactor.run ops x i = x i := by
  induction ops generalizing x with
  | nil => rfl
  | cons e ops ih =>
    change MatrixAlgorithms.SparseFactor.run ops (e.apply x) i = _
    rw [ih (fun _ he => h _ (List.mem_cons_of_mem _ he))]
    simp [Edit.apply,Pi.single_eq_of_ne (h e (by simp))]

private theorem left_inverse {ops : List (Edit n)}
    (h : ops.Pairwise (fun a b => a.src ≠ b.dst)) (x : Vec n) :
    lower ops *ᵥ MatrixAlgorithms.SparseFactor.run ops x = x := by
  induction ops generalizing x with
  | nil => exact one_mulVec x
  | cons e ops ih =>
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp h
    change lower (e :: ops) *ᵥ MatrixAlgorithms.SparseFactor.run ops (e.apply x) = _
    rw [lower,sub_mulVec,ih tail,single_mulVec,unchanged ops _ fresh]
    simp [Edit.apply,Function.update_of_ne (Ne.symm e.distinct),Pi.single]

private theorem column {k : Fin n} {e : Edit n} (he : e ∈ edits A k) :
    e.src = k ∧ A e.dst k ≠ 0 := by
  obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp he
  unfold record at eq
  split_ifs at eq
  simp at eq
  subst e
  exact ⟨rfl,by assumption⟩

private theorem ordered (tr : Trace A l s E) :
    s.ops.Pairwise (fun a b => a.src ≠ b.dst) ∧
      ∀ e ∈ s.ops, l.reverse.idxOf e.src < l.reverse.idxOf e.dst := by
  induction tr with
  | start => simp
  | @step l s E prev net k M loc ih =>
    have fresh (e : Edit n) (he : e ∈ edits s.mat k) : e.dst ∉ l := by
      intro hm
      exact (column he).2 (prev.isolated hm k ((column he).1 ▸ e.distinct))
    have mem (e : Edit n) (he : e ∈ s.ops) : e.src ∈ l.reverse :=
      List.idxOf_lt_length_iff.mp ((ih.2 e he).trans_le List.idxOf_le_length)
    constructor
    · refine List.pairwise_append.mpr ⟨ih.1,?_,?_⟩
      · apply List.pairwise_of_forall_mem_list
        intro a ha b hb
        rw [(column ha).1,← (column hb).1]
        exact Ne.symm b.distinct
      intro a ha b hb eq
      apply fresh b hb
      simpa [eq] using mem a ha
    intro e he
    rw [List.reverse_cons]
    rcases List.mem_append.mp he with he|he
    · rw [List.idxOf_append_of_mem (mem e he),List.idxOf_append]
      split
      · exact ih.2 e he
      exact (List.idxOf_lt_length_iff.mpr (mem e he)).trans_le (Nat.le_add_left _ _)
    have outside : e.dst ∉ l.reverse ++ [k] := by
      simp [fresh e he,← (column he).1,e.distinct]
    rw [List.idxOf_eq_length_iff.mpr outside]
    exact List.idxOf_lt_length_iff.mpr (by simp [(column he).1])

private theorem off_diag (ops : List (Edit n)) (i j : Fin n)
    (h : ∀ e ∈ ops, ¬ (e.dst = i ∧ e.src = j)) : lower ops i j = (1 : Mat n) i j := by
  induction ops with
  | nil => rfl
  | cons e ops ih =>
    rw [lower,Matrix.sub_apply,single_apply,ite_eq_right (h e (by simp)),sub_zero]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem lower_nnz (ops : List (Edit n)) : nnz (lower ops) ≤ n + ops.length := by
  let diag := univ.image (fun i : Fin n => (i,i))
  let entries := ops.map (fun e => (e.dst,e.src))
  refine (card_le_card (t := diag ∪ entries.toFinset) ?_).trans
    ((card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (by simp))
      (entries.toFinset_card_le.trans (by simp [entries]))))
  rintro ⟨i,j⟩ h
  by_cases eq : i = j
  · subst j
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  apply mem_union_right
  by_contra no
  apply (mem_filter.mp h).2
  change lower ops i j = 0
  rw [off_diag _ _ _ ?_,Matrix.one_apply,ite_eq_right eq]
  intro e he h
  exact no (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,Prod.ext h.1 h.2⟩))

theorem Trace.triangular (tr : Trace A l s E) (done : Complete l) :
    (∃ σ, UnitLower (lower s.ops) σ) ∧
    ∀ x, MatrixAlgorithms.SparseFactor.run (transposed s.ops) ((lower s.ops)ᵀ *ᵥ x) = x := by
  obtain ⟨pw,lt⟩ := ordered tr
  constructor
  · let f (i : Fin n) := l.reverse.idxOf i
    have inj : Function.Injective f := fun i j h =>
      (List.idxOf_inj (List.mem_reverse.mpr (done i))).mp h
    let U := univ.image f
    have card : U.card = n := (card_image_of_injective _ inj).trans (by simp)
    let g (i : Fin n) : U := ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
    let rank (i : Fin n) := (U.orderIsoOfFin card).symm (g i)
    have mono {i j : Fin n} (h : rank i < rank j) : f i < f j :=
      show g i < g j from (U.orderIsoOfFin card).symm.lt_iff_lt.mp h
    have one : Function.Injective rank := fun i j h =>
      inj (congrArg Subtype.val ((U.orderIsoOfFin card).symm.injective h))
    refine ⟨Equiv.ofBijective rank (Finite.injective_iff_bijective.mp one),?_,?_⟩
    · intro i
      rw [off_diag,Matrix.one_apply,ite_eq_left rfl]
      exact fun e _ h => e.distinct (h.1.trans h.2.symm)
    intro i j hij
    have less := mono hij
    rw [off_diag,Matrix.one_apply,ite_eq_right (fun eq => (ne_of_lt less) (congrArg f eq))]
    rintro e he ⟨rfl,rfl⟩
    exact (lt e he).not_ge less.le
  intro x
  funext i
  have h := congrArg (fun y => dotProduct y x) (left_inverse pw (Pi.single i 1))
  rw [dotProduct_comm, dotProduct_mulVec,← mulVec_transpose,dotProduct_comm,adjoint,
    single_dotProduct,one_mul,single_dotProduct,one_mul] at h
  exact h

end
end GraphAlgorithms.Schur
