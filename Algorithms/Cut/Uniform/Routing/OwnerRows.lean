import Algorithms.Cut.Uniform.Routing.Theory.Numbered
import Algorithms.Cut.Uniform.SparseTests.Owners.Input
import Algorithms.Graph.Congestion.Refinement
import Algorithms.Machine.Record.FieldAt
import Algorithms.Matrix.Indexed.RowRanks

/-! Number proper blocks directly from the row words of the hierarchy.
The vertex permutation is shared with the original graph encoding. -/
noncomputable section
namespace UniformCut.Routing.Partitions
open GraphAlgorithms.Congestion MatrixAlgorithms MatrixAlgorithms.Kernel
open MatrixAlgorithms.Indexed.RowHistogram RAMLib RAMLib.Algebraic
open Cslib.GenericRAM SparseTests.Owners
variable {V : Type} [Fintype V] [DecidableEq V] (ps : List (V → V))
local notation "N" => Fintype.card V
local notation "ord" => Fintype.equivFin V
local notation "L" => ps.length*N

def tableLabels (i : Fin (ps.length * Fintype.card V)) :=
  labels (Fintype.equivFin V) (ps.get i.divNat) i.modNat

def physical (l : Fin ps.length) (v : Fin (Fintype.card V)) :=
  numbered ps l ((Fintype.equivFin V).symm v)

omit [DecidableEq V] in
theorem label_key (l : Fin ps.length) (v : V) :
    key (tableLabels ps) (keyOrder ps (l,v)) = keyOrder ps (l,ps.get l v) := by
  let e := keyOrder ps
  let i := e (l,v)
  have eq : finProdFinEquiv.symm i = (l,ord v) := Equiv.symm_apply_apply _ _
  have a : i.divNat = l := congrArg Prod.fst eq
  have b : i.modNat = ord v := congrArg Prod.snd eq
  change finProdFinEquiv (i.divNat,labels ord (ps.get i.divNat) i.modNat) = _
  rw [a,b,labels,Equiv.symm_apply_apply]
  rfl

theorem histogram_at (l : Fin ps.length) (v : V) :
    counts (tableLabels ps) (keyOrder ps (l,v)) = ((block (ps.get l) v).card : ℝ) := by
  unfold counts scattered
  rw [Pi.zero_apply,zero_add,← (keyOrder ps).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [label_key,Equiv.apply_eq_iff_eq,Prod.mk.injEq,ite_and,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  simp [block,Finset.sum_boole,eq_comm]

theorem accepts (i : Fin (ps.length * Fintype.card V)) :
    valid ps ((keyOrder ps).symm i) ↔
      0 < counts (tableLabels ps) i ∧ counts (tableLabels ps) i < (N : ℝ) := by
  obtain ⟨⟨l,v⟩,rfl⟩ := (keyOrder ps).surjective i
  rw [Equiv.symm_apply_apply,histogram_at]
  simp only [valid,Nat.cast_pos,Nat.cast_lt,Finset.card_pos]
  have le := Finset.card_le_univ (block (ps.get l) v)
  rw [lt_iff_le_and_ne,and_iff_right le]
  simp only [Ne,Finset.card_eq_iff_eq_univ]

theorem entry_at (i : Fin (ps.length * Fintype.card V)) :
    min (countTests ps) (Rank.entry (keyOrder ps) (valid ps) (key (tableLabels ps) i)) =
      (flat (physical ps) i).val := by
  obtain ⟨⟨l,v⟩,rfl⟩ := (keyOrder ps).surjective i
  rw [label_key]
  have eq : keyOrder ps (l,v) = finProdFinEquiv (l,ord v) := rfl
  rw [eq,get_flat,physical,Equiv.symm_apply_apply,numbered,owner,Rank.entry,Equiv.symm_apply_apply]
  split
  next h =>
    let x : Index ps := ⟨(l,ps.get l v),h⟩
    exact min_eq_right (numbering ps x).isLt.le
  next h =>
    exact min_eq_left ((Fintype.card_subtype_le _).trans_eq
      ((Fintype.card_congr (keyOrder ps)).trans (Fintype.card_fin _)))

variable {p q r w : ℕ} {s : D}

omit [DecidableEq V] in
theorem stored_labels (rows : OutputsSlice s.mem p (ps.flatMap (Refinement.row ord))) :
    Indices s p (tableLabels ps) := by
  intro i
  obtain ⟨⟨l,x⟩,rfl⟩ := (finProdFinEquiv (m := ps.length) (n := N)).surjective i
  have eq := Record.fieldAt rows (fun P _ => Refinement.row_length ord P) l x.isLt
    (v := .inl (labels ord (ps.get l) x).val)
    (by simp [Refinement.row,Indexed.Levels.words])
  rw [Nat.add_assoc,add_comm (N*l.val)] at eq
  have inv := (finProdFinEquiv (m := ps.length) (n := N)).symm_apply_apply (l,x)
  unfold tableLabels
  rw [show (finProdFinEquiv (l,x)).divNat = l from congrArg Prod.fst inv,
    show (finProdFinEquiv (l,x)).modNat = x from congrArg Prod.snd inv]
  exact eq

theorem number_rows (rows : OutputsSlice s.mem p (ps.flatMap (Refinement.row ord)))
    (h : Bounds s (L)) (src : s.regs 5 = .inl p)
    (dst : s.regs 4 = .inl q) (cur : s.regs 13 = .inl q) (len : s.regs 14 = .inl (L))
    (cols : s.regs 15 = .inl N) (out : s.regs 6 = .inl r)
    (wide : N < 2^w) (safe : p+(L) ≤ q) (room : q+(L) < 2^w) (fit : (L)+1 < 2^w)
    (gap : r+(L) ≤ q) (next : p+(L) ≤ r ∨ r ≤ p) :
    ∃ t, ExecWithin w groupRanks s t (42*(L)+18) ∧
      t.regs 13 = .inl (countTests ps) ∧ Indices t r (flat (physical ps)) ∧
      ∀ j, (j < r ∨ r+(L) ≤ j) → (j < q ∨ q+(L) ≤ j) → t.mem j = s.mem j := by
  obtain ⟨t,run,num,ans,rest⟩ := groupRanks_spec (tableLabels ps) (keyOrder ps) (valid ps)
    (accepts ps) h src dst cur len cols out (stored_labels ps rows) wide safe room fit gap next
  exact ⟨t,run,num,fun i => (ans i).trans (congrArg Sum.inl (entry_at ps i)),rest⟩

end UniformCut.Routing.Partitions
