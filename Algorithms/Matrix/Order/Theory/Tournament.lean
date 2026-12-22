import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Binary tournament on n leaves. Real keys are immutable and the tree
stores vertex numbers. Number n marks an exhausted leaf. -/
namespace MatrixAlgorithms.Tournament
noncomputable section
open Finset
abbrev Table := ℕ → ℕ
abbrev Keys := ℕ → ℝ
variable {n i j k : ℕ} {x : Keys} {t a r : Table}

def pick (n : ℕ) (x : Keys) (l r : ℕ) :=
  if l < n then
    if r < n then
      if x r < x l then r else l
    else l
  else r

def Beats (n : ℕ) (x : Keys) (u v : ℕ) := v < n → u < n ∧ x u ≤ x v

theorem Beats.trans {u v w : ℕ} (h : Beats n x u v) (g : Beats n x v w) :
    Beats n x u w := by
  intro hw
  obtain ⟨hv, le⟩ := g hw
  exact ⟨(h hv).1, (h hv).2.trans le⟩

theorem pick_ok (n : ℕ) (x : Keys) (l r : ℕ) :
    (pick n x l r = l ∨ pick n x l r = r) ∧
    Beats n x (pick n x l r) l ∧ Beats n x (pick n x l r) r := by
  unfold Beats pick
  split_ifs <;> simp_all
  exact le_of_lt (by assumption)

def best (n : ℕ) (x : Keys) (t : Table) (j : ℕ) :=
  pick n x (t (2*j)) (t (2*j+1))

/-- Every match has been played except possibly the one at d.
Taking d = 0 certifies the entire tournament. -/
def Ready (n : ℕ) (x : Keys) (t : Table) (d : ℕ) :=
  ∀ j, 0 < j → j < n → j ≠ d → t j = best n x t j

theorem best_update (x : Keys) (n : ℕ) (t : Table) (u : ℕ) (h : j ≠ i/2) :
    best n x (Function.update t i u) j = best n x t j := by
  simp [best, show 2*j ≠ i by omega, show 2*j+1 ≠ i by omega]

theorem replace_leaf (h : Ready n x t 0) (hi : n ≤ i) :
    Ready n x (Function.update t i n) (i/2) := by
  intro j hj hn hj'
  rw [best_update x n t n hj', Function.update_of_ne (show j ≠ i by omega), h j hj hn hj.ne']

def play (n : ℕ) (x : Keys) (t : Table) (i : ℕ) :=
  Function.update t i (best n x t i)

theorem ready_play (h : Ready n x t i) :
    Ready n x (play n x t i) (i/2) := by
  intro j hj hn hj'
  unfold play
  rw [best_update x n t _ hj']
  by_cases he : j = i
  · subst j; simp
  rw [Function.update_of_ne he, h j hj hn he]

theorem root_beats (h : Ready n x t 0) (hi : 0 < i) (hin : i < 2*n) :
    Beats n x (t 1) (t i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases eq : i = 1
    · subst i; exact fun hi => ⟨hi,le_rfl⟩
    have hp : 0 < i/2 := by omega
    apply (ih (i/2) (by omega) hp (by omega)).trans
    have win : Beats n x (best n x t (i/2)) (t (2*(i/2))) ∧
        Beats n x (best n x t (i/2)) (t (2*(i/2)+1)) :=
      (pick_ok _ _ _ _).2
    rw [h _ hp (by omega) hp.ne']
    rcases (show 2*(i/2) = i ∨ 2*(i/2)+1 = i by omega) with he|he
    · rw [he] at win; exact win.1
    · rw [he] at win; exact win.2

theorem from_leaf {i : ℕ} (h : Ready n x t 0) (hi : 0 < i) (hin : i < 2*n) :
    ∃ j, j < n ∧ t i = t (n+j) := by
  by_cases lt : i < n
  · have eq := h i hi lt hi.ne'
    rcases (pick_ok n x (t (2*i)) (t (2*i+1))).1 with l|r
    · obtain ⟨j,hj,e⟩ := from_leaf h (i := 2*i) (by omega) (by omega)
      exact ⟨j,hj,eq.trans (l.trans e)⟩
    · obtain ⟨j,hj,e⟩ := from_leaf h (i := 2*i+1) (by omega) (by omega)
      exact ⟨j,hj,eq.trans (r.trans e)⟩
  exact ⟨i-n, by omega, by rw [Nat.add_sub_of_le (by omega : n ≤ i)]⟩
termination_by 2*n-i
decreasing_by all_goals omega

/-- The first k outputs have distinct inverse ranks. Live leaves are
exactly the remaining inputs. This invariant ignores internal nodes. -/
structure Prefix (n : ℕ) (x : Keys) (a r t : Table) (k : ℕ) : Prop where
  bound : ∀ i, i < k → a i < n
  inverse : ∀ i, i < k → r (a i) = i
  sorted : ∀ i j, i ≤ j → j < k → x (a i) ≤ x (a j)
  before : ∀ i, i < k → ∀ j, j < n → t (n+j) = j → x (a i) ≤ x j
  leaves : ∀ j, j < n →
    (t (n+j) = j ∧ ∀ i, i < k → a i ≠ j) ∨ (t (n+j) = n ∧ ∃ i, i < k ∧ a i = j)

theorem Prefix.winner (h : Prefix n x a r t k) (ok : Ready n x t 0) (hk : k < n) :
    t 1 < n ∧ t (n + t 1) = t 1 ∧ ∀ i, i < k → a i ≠ t 1 := by
  have avail : ∃ j, j < n ∧ t (n+j) = j := by
    by_contra! hn
    have sub : range n ⊆ (range k).image a := by
      intro j hj
      have hj' := mem_range.mp hj
      obtain ⟨i,hi,e⟩ := ((h.leaves j hj').resolve_left (fun ht => hn j hj' ht.1)).2
      exact mem_image.mpr ⟨i,mem_range.mpr hi,e⟩
    have bound := (card_le_card sub).trans card_image_le
    simp only [card_range] at bound
    omega
  obtain ⟨p,hp,live⟩ := avail
  have root : t 1 < n := (root_beats ok (i := n+p) (by omega) (by omega)
    (by rw [live]; exact hp)).1
  obtain ⟨l,hl,le⟩ := from_leaf ok (i := 1) (by omega) (by omega)
  have active := (h.leaves l hl).resolve_right (by rintro ⟨e,_⟩; omega)
  rw [le.trans active.1]
  exact ⟨hl,active⟩

theorem Prefix.extend (h : Prefix n x a r t k) (ok : Ready n x t 0) (hk : k < n) :
    Prefix n x (Function.update a k (t 1)) (Function.update r (t 1) k)
      (Function.update t (n+t 1) n) (k+1) := by
  obtain ⟨win,active,fresh⟩ := h.winner ok hk
  constructor
  · intro i hi
    by_cases e : i = k
    · subst i; simpa using win
    rw [Function.update_of_ne e]
    exact h.bound _ (by omega)
  · intro i hi
    by_cases e : i = k
    · subst i; rw [Function.update_self, Function.update_self]
    rw [Function.update_of_ne e, Function.update_of_ne (fresh i (by omega)), h.inverse _ (by omega)]
  · intro i j hij hj
    by_cases e : i = k
    · rw [show j = i by omega]
    rw [Function.update_of_ne e]
    by_cases f : j = k
    · subst j; rw [Function.update_self]
      exact h.before _ (by omega) _ win active
    rw [Function.update_of_ne f]
    exact h.sorted _ _ hij (by omega)
  · intro i hi j hj live
    have ne : n+j ≠ n+t 1 := by
      intro he
      rw [he,Function.update_self] at live
      omega
    rw [Function.update_of_ne ne] at live
    by_cases e : i = k
    · subst i; rw [Function.update_self]
      have least := root_beats ok (i := n+j) (by omega) (by omega)
      rw [live] at least
      exact (least hj).2
    rw [Function.update_of_ne e]
    exact h.before _ (by omega) _ hj live
  · intro j hj
    by_cases eq : j = t 1
    · subst j
      exact Or.inr ⟨by simp, k, by omega, by simp⟩
    rw [Function.update_of_ne (show n+j ≠ n+t 1 by omega)]
    rcases h.leaves j hj with ⟨live,old⟩|⟨dead,p,hp,e⟩
    · refine Or.inl ⟨live, fun i hi => ?_⟩
      by_cases he : i = k
      · subst i; simpa using Ne.symm eq
      rw [Function.update_of_ne he]
      exact old i (by omega)
    · exact Or.inr ⟨dead,p,by omega,by rw [Function.update_of_ne (by omega : p ≠ k), e]⟩

theorem Prefix.permutation (h : Prefix n x a r t n) :
    ∃ π : Equiv.Perm (Fin n), Monotone (fun i => x (π i).val) ∧
      (∀ i : Fin n, a i = (π i).val) ∧ (∀ i : Fin n, r i = (π.symm i).val) := by
  let f : Fin n → Fin n := fun i => ⟨a i, h.bound i i.isLt⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e : a i = a j := congrArg Fin.val eq
    exact Fin.ext ((h.inverse i i.isLt).symm.trans ((congrArg r e).trans (h.inverse j j.isLt)))
  let π := Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  refine ⟨π, fun i j hij => h.sorted _ _ hij j.isLt, fun i => rfl, ?_⟩
  intro i
  have inv : r (π (π.symm i)).val = (π.symm i).val := h.inverse _ (π.symm i).isLt
  rwa [π.apply_symm_apply] at inv

theorem Prefix.play (h : Prefix n x a r t k) (hi : i < n) :
    Prefix n x a r (Tournament.play n x t i) k := by
  have eq (j : ℕ) : Tournament.play n x t i (n+j) = t (n+j) :=
    Function.update_of_ne (by omega : n+j ≠ i) _ _
  refine ⟨h.bound,h.inverse,h.sorted,?_,?_⟩
  · intro l hl j hj live
    rw [eq] at live
    exact h.before _ hl _ hj live
  intro j hj
  rw [eq]
  exact h.leaves _ hj

def depth (i : ℕ) := if i = 0 then 0 else Nat.log 2 i + 1

theorem depth_step (hi : i ≠ 0) : depth i = depth (i/2)+1 := by
  by_cases one : i = 1
  · subst i; simp [depth]
  have h := Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ i)
  rw [depth, ite_eq_right hi, depth, ite_eq_right (by omega : i/2 ≠ 0), h]


/-- Completed matches in a bottom-up build, including the unmodified leaves. -/
structure Built (n : ℕ) (x : Keys) (t : Table) (d : ℕ) : Prop where
  leaves : ∀ j, j < n → t (n+j) = j
  played : ∀ j, d ≤ j → 0 < j → j < n → t j = best n x t j

theorem Built.step (h : Built n x t i) (hi : 1 < i) (hn : i ≤ n) :
    Built n x (play n x t (i-1)) (i-1) := by
  constructor
  · intro j hj
    rw [play,Function.update_of_ne (by omega : n+j ≠ i-1),h.leaves _ hj]
  · intro j hj pos lt
    unfold play
    rw [best_update _ _ _ _ (by omega : j ≠ (i-1)/2)]
    by_cases eq : j = i-1
    · rw [eq,Function.update_self]
    rw [Function.update_of_ne eq,h.played j (by omega) pos lt]

end
end MatrixAlgorithms.Tournament
