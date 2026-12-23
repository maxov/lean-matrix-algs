import Algorithms.Graph.MaxFlow.Theory.SignedGame
import Algorithms.Graph.FairFlow.Theory.SeedTable
import Algorithms.Matrix.Sparse.Theory.Compress

/-! Physical order and local formulas for building saddle operators.
A record is addressed by a level, an edge, an endpoint and a sign.
Both operators use the same address calculation. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries
open LevelOrder MatrixAlgorithms

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (ps : List (V → V))
local notation "R" => Fintype.card E
local notation "Z" => Fintype.card (Slot E ps)

def position : Slot E ps ≃ Fin Z :=
  let a : Slot E ps ≃ (Fin ps.length × Fin R) × (Fin 2 × Fin 2) :=
    { toFun := fun (e,i,b,d) => ((i,Fintype.equivFin E e),finTwoEquiv.symm b,finTwoEquiv.symm d)
      invFun := fun ((i,e),b,d) => ((Fintype.equivFin E).symm e,i,finTwoEquiv b,finTwoEquiv d)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  (a.trans ((Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv)).trans
    (finCongr (by rw [records]; ring))

omit [Fintype V] [DecidableEq V] in
theorem position_val (e : E) (i : Fin ps.length) (b d : Bool) :
    (position ps (e,i,b,d)).val =
      (Fintype.card E*i.val+(Fintype.equivFin E e).val)*4+b.toNat*2+d.toNat := by
  change (finTwoEquiv.symm d).val + 2*(finTwoEquiv.symm b).val +
    4*((Fintype.equivFin E e).val+R*i.val) = _
  have val (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  rw [val,val]; omega

def permutation : Equiv.Perm (Fin Z) := (position ps).symm.trans (Fintype.equivFin _)

def data (ab : Bool) := (orderedTable G ps ab).retain (permutation ps)

def label (i : Fin ps.length) (v : V) :=
  (rowOrder (Fin ps.length × V)).symm (some ((decode V ps.length).symm (i,ps.get i v)))

omit [DecidableEq V] in
theorem label_val (i : Fin ps.length) (v : V) :
    (label ps i v).val = (Fintype.equivFin V (ps.get i v)).val + Fintype.card V*i.val + 1 := by
  rw [label,← testNumber_succ,number]

omit [DecidableEq V] in
theorem same (i : Fin ps.length) (v w : V) :
    (label ps i v).val = (label ps i w).val ↔ ps.get i v = ps.get i w := by
  simp [label,Fin.val_inj]

theorem cost (u : V) (i : Fin ps.length) (v : V) :
    G.seedCosts (tests ps) u (label ps i v) = G.cut (testsAt ps (i,ps.get i v)) := by
  unfold seedCosts seedPart
  simp only [Function.comp_apply,label,show rowAt (I := Fin ps.length × V) = rowOrder _ from rfl,
    Equiv.apply_symm_apply,seedCandidate,tests]

theorem row (ab : Bool) (e : E) (i : Fin ps.length) (b d : Bool) :
    (data G ps ab).row (position ps (e,i,b,d)) = Fintype.equivFin E e := by
  simp [data,orderedTable,COO.retain,COO.reindex,table,permutation]

theorem col (ab : Bool) (e : E) (i : Fin ps.length) (b d : Bool) :
    ((data G ps ab).col (position ps (e,i,b,d))).val =
      ((label ps i (if d then G.src e else G.dst e)).val - 1)*2 + b.toNat := by
  simp only [data,orderedTable,COO.retain,COO.reindex,table,permutation,Function.comp_apply,
    Equiv.trans_apply,Equiv.symm_apply_apply,signedTest,address_val,label_val,Nat.add_sub_cancel]

def scalar (ab b d : Bool) (x y : ℕ) (c h : ℝ) :=
  if x = y then 0 else
    let r := c/(h+h)
    if ab then r else if b = d then -r else r

theorem weight (ab : Bool) (u : V) (e : E) (i : Fin ps.length) (b d : Bool) :
    (data G ps ab).value (position ps (e,i,b,d)) =
      scalar ab b d (label ps i (G.src e)).val (label ps i (G.dst e)).val (G.cap e)
        (G.seedCosts (tests ps) u (label ps i (if d then G.src e else G.dst e))) := by
  have div (v : V) : 0 ≤ G.cap e / (G.cut (testsAt ps (i,ps.get i v)) +
      G.cut (testsAt ps (i,ps.get i v))) :=
    div_nonneg (G.nonneg e) (add_nonneg (G.cut_nonneg _) (G.cut_nonneg _))
  have scaleZero (j) : scale G (testsAt ps) 0 j = G.cut (testsAt ps j) + G.cut (testsAt ps j) := by
    unfold scale
    split <;> simp_all only [add_zero,two_mul]
  simp only [data,orderedTable,COO.retain,COO.reindex,table,permutation,Function.comp_apply,
    Equiv.trans_apply,Equiv.symm_apply_apply,signedTest,coefficient,scaleZero,cost,scalar,same]
  have cr (v : V) : G.cross (testsAt ps (i,v)) e =
      (if ps.get i (G.src e) = v then 1 else 0) - (if ps.get i (G.dst e) = v then 1 else 0) := by
    simp [cross,testsAt]
  rw [cr]
  by_cases h : ps.get i (G.src e) = ps.get i (G.dst e)
  · simp [h,transform,-List.get_eq_getElem]
  cases d <;> cases b <;> cases ab <;>
    simp [transform,signOf,h,Ne.symm h,neg_div,abs_of_nonneg (div _),-List.get_eq_getElem]

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries
