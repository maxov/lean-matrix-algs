import Algorithms.Graph.Congestion.Theory.Core
import Algorithms.Graph.Congestion.Theory.AppendixB
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Check the distinction between the displayed bound in LRW Claim B.1
and assumption (⋆) of Theorem 5.10. All hypotheses for the input hierarchy
hold on a three-vertex path. The issue is the extra source term s₀. -/
noncomputable section
namespace GraphAlgorithms.Congestion.TrimmingCheck
open Finset

private def path : Network (Fin 3) (Fin 2) where
  src := ![0,1]
  dst := ![1,2]
  cap := ![4,1]
  nonneg e := by fin_cases e <;> norm_num

private def part : Fin 3 → Fin 3 := ![0,0,2]

private theorem step : path.Step 1 1 id part := by
  constructor
  · intro d bal bd
    have left : block part 0 = {0,1} := by ext i; fin_cases i <;> simp [part]
    have right : block part 2 = {2} := by ext i; fin_cases i <;> simp [part]
    have h := bal 0
    have k := bal 2
    norm_num [left,right] at h k
    have b := bd 0
    norm_num [Network.degree,Network.column,refine_eq,Fin.sum_univ_succ,path] at b
    refine ⟨![d 0,0],?_,?_⟩
    · ext i
      fin_cases i <;> norm_num [path,Network.net,Network.column,Fin.sum_univ_succ] <;> linarith
    intro e
    fin_cases e <;> norm_num [path,b]
  refine ⟨![0,2,0],?_,![0,-1],?_,?_⟩
  · intro v
    fin_cases v <;> norm_num [path,Network.degree,Network.column,Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> norm_num [path,part,Network.net,Network.degree,Network.column,Fin.sum_univ_succ]
  intro e
  fin_cases e <;> norm_num [path]

private def φ : ℝ := 1/100
private def ε : ℝ := 1/4
private def γ := ε * φ / 2
private def B := max 1 ((12*φ + ε*γ) * (1+2))

/-- The input R is allowed to be any subset in Theorem 5.12. Here the
boundary of R inside A has capacity four, all entering the same part. -/
theorem fails_compatibility :
    (∀ e, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ path.cap e = k) ∧
    (0 < ε ∧ ε ≤ 1) ∧ (0 < γ ∧ γ ≤ 1) ∧ 0 < φ ∧ 1 ≤ B ∧
    [id,part].IsChain (path.Step 1 1) ∧
    path.BoundaryFlow part univ 1 ∧
    (∀ Q ∈ levels id [part], ∀ x,
      (∑ v ∈ block Q x ∩ univ, path.trimSink part univ {0} φ v) +
        ε*γ * path.cut (block Q x ∩ univ) ≤ B * path.cut (block Q x)) ∧
    ¬ path.Compatible univ γ (path.trimSource part univ {0} ε φ)
      (path.trimSink part univ {0} φ) (levels id [part]) B := by
  refine ⟨?_, by norm_num [ε], by norm_num [γ,ε,φ], by norm_num [φ],le_max_left _ _,
    List.isChain_cons_cons.mpr ⟨step,by simp⟩,
    path.initial_boundary part (by norm_num), ?_, ?_⟩
  · intro e
    refine ⟨![4,1] e,?_⟩
    fin_cases e <;> norm_num [path]
  · intro Q hq x
    exact (path.initial_boundary part (by norm_num : (0:ℝ) ≤ 1)).displayed
      (ps := [part]) (by norm_num [φ]) (by norm_num [ε]) (by norm_num [γ,ε,φ]) _ hq x
  intro h
  have b := h part (by simp [levels]) 0
  have left : block part 0 = {0,1} := by ext i; fin_cases i <;> simp [part]
  simp only [left] at b
  norm_num [Network.trimSource,Network.trimSink,Network.trimSupply,Network.induced,
    Network.incident,Network.rootWeight,Network.degree,Network.cut,Network.cross,Network.column,
    Fin.sum_univ_succ,refine_eq,label_eq,path,part,B,γ,ε,φ] at b

/-- The corrected routine works on the same instance. -/
example : ∃ S, path.Trimmed part univ {0} S φ ε :=
  Network.exists_trimmed (ps := [part]) (path.initial_boundary _ (by norm_num : (0:ℝ) ≤ 1))
    (subset_univ _) (by norm_num [ε]) (by norm_num [φ])

end GraphAlgorithms.Congestion.TrimmingCheck

namespace GraphAlgorithms.Congestion.DeliveryCheck
open Finset Network

/- For Claim B.2 even a compatible, exact fair call can lose delivery
when deleting R. On the path below one unit travels through vertex 1
from vertex 0. The surviving vertex 0 would have to absorb it all. -/
private def path : Network (Fin 4) (Fin 3) where
  src := ![0,1,2]
  dst := ![1,2,3]
  cap := ![1,2,16]
  nonneg e := by fin_cases e <;> norm_num

private def R : Finset (Fin 4) := {1}
private def φ : ℝ := 1/32
private def ε : ℝ := 1/4
private def γ := ε*φ/2
private def β := max 1 ((12*φ + ε*γ)*(4+2))
private def stars := path.spokes univ id γ (path.trimSource id univ R ε φ)
  (path.trimSink id univ R φ)

private theorem deg : path.rootWeight id univ = ![1,3,18,16] := by
  ext v
  fin_cases v <;> norm_num [rootWeight,degree,refine_eq,path,column,Fin.sum_univ_succ]

private theorem supply : path.trimSupply univ R = ![1,0,2,0] := by
  ext v
  fin_cases v <;> norm_num [trimSupply,incident,induced,degree,label_eq,path,column,
    Fin.sum_univ_succ,R]

private theorem compatible : path.Compatible univ γ (path.trimSource id univ R ε φ)
    (path.trimSink id univ R φ) (levels id []) β := by
  intro P h x
  have e : P = id := by simpa [levels] using h
  subst P
  rw [show block id x = {x} by ext; simp]
  simp only [inter_univ,sum_singleton,trimSource,trimSink,supply,deg]
  fin_cases x <;> norm_num [R,φ,ε,γ,β,cut,cross,path,Fin.sum_univ_succ]

private theorem nn : ∀ i v, v ∈ (univ : Finset (Fin 4)) → 0 ≤ stars i v :=
  path.original_nonneg id univ R (by norm_num [ε]) (by norm_num [φ])

private def S : Finset (Fin 4 ⊕ Option Bool) := {.inr source}
private def flow : Fin 3 ⊕ Option Bool × Fin 4 → ℝ
  | .inl e => ![1,131/128,0] e
  | .inr (none,_) => 0
  | .inr (some true,v) => ![129,3,274,16] v / 128
  | .inr (some false,v) => -(![1,0,405,16] v / 128)

private theorem fair {a : ℝ} (ha : 1 ≤ a) : (path.attach univ stars nn).Fair (.inr source) (.inr sink) a S flow := by
  constructor
  · simp [Separates,S,source,sink]
  · rintro (e|⟨_|(_|_),v⟩)
    · fin_cases e <;> norm_num [flow,Network.attach,induced,path]
    all_goals
      simp [Network.attach,stars,spokes,trimSource,trimSink,deg,supply]
      fin_cases v <;> norm_num [flow,γ,φ,ε,R]
  · refine ⟨422/128,?_⟩
    ext (v|i)
    · rw [attach_net,Fintype.sum_option,Fintype.sum_bool]
      fin_cases v <;> norm_num [net,column,induced,path,flow,pair,Fin.sum_univ_succ]
    rw [attach_hub]
    rcases i with _|(_|_) <;> norm_num [flow,pair,source,sink,Fin.sum_univ_succ]
  rintro (e|⟨_|(_|_),v⟩)
  all_goals simp [Network.attach,cross,S,source]
  simp only [stars,spokes,trimSource,deg,supply]
  fin_cases v <;> norm_num [flow,φ,ε] <;> linarith

theorem fails_delivery :
    (∀ e, 1 ≤ path.cap e ∧ path.cap e ≤ 16) ∧
    path.BoundaryFlow id univ 4 ∧
    path.Compatible univ γ (path.trimSource id univ R ε φ)
      (path.trimSink id univ R φ) (levels id []) β ∧
    (path.attach univ stars nn).Fair (.inr source) (.inr sink) 1 S flow ∧
    (path.attach univ stars nn).Fair (.inr source) (.inr sink) (1+ε) S flow ∧
    ¬path.Delivers id univ (R ∪ leaves S) φ := by
  refine ⟨?_,path.initial_boundary id (by norm_num),compatible,fair le_rfl,fair (by norm_num [ε]),?_⟩
  · intro e
    fin_cases e <;> norm_num [path]
  have empty : leaves S = ∅ := by ext; simp [S]
  rw [empty,union_empty]
  intro h
  have b := Absorbs.bound h {0}
  rw [deg] at b
  norm_num [masked,incident,degree,label_eq,column,cut,cross,induced,R,φ,path,
    Fin.sum_univ_succ] at b

example : ∃ B, path.Trimmed id univ R B φ ε :=
  Network.exists_trimmed (ps := []) (path.initial_boundary _ (by norm_num : (0:ℝ) ≤ 4))
    (subset_univ _) (by norm_num [ε]) (by norm_num [φ])

private theorem outside {T : Finset (Fin 4 ⊕ Option Bool)} {j : Fin 3 ⊕ Option Bool × Fin 4 → ℝ}
    (h : (path.attach univ stars nn).Fair (.inr source) (.inr sink) (1+ε) T j) :
    (0 : Fin 4) ∉ leaves T := by
  have budget := h.star_bounds (by norm_num [ε])
  have total : (1+ε) * ∑ v, stars source v = 2110/512 := by
    norm_num [stars,source,spokes,trimSource,supply,deg,φ,ε,Fin.sum_univ_succ]
  rw [total] at budget
  have s := sum_nonneg (s := univ \ leaves T) fun v _ => nn source v (mem_univ _)
  have t := sum_nonneg (s := univ ∩ leaves T) fun v _ => nn sink v (mem_univ _)
  have h2 : (2 : Fin 4) ∉ leaves T := by
    intro two
    have lo := single_le_sum (s := univ ∩ leaves T) (fun v _ => nn sink v (mem_univ _))
      (mem_inter.mpr ⟨mem_univ _,two⟩)
    rw [show stars sink 2 = 27/4 by norm_num [stars,sink,spokes,trimSink,deg,φ,R]] at lo
    linarith only [budget,lo,s,(path.induced univ).cut_nonneg (leaves T)]
  have h1 : (1 : Fin 4) ∉ leaves T := by
    intro one
    have lo := single_le_sum (s := univ \ leaves T) (fun v _ => nn source v (mem_univ _))
      (mem_sdiff.mpr ⟨mem_univ _,h2⟩)
    rw [show stars source 2 = 274/128 by
      norm_num [stars,source,spokes,trimSource,supply,deg,φ,ε]] at lo
    have edge : 2 ≤ (path.induced univ).cut (leaves T) := by
      apply le_trans _ (single_le_sum (f := fun i =>
        |(path.induced univ).cross (leaves T) i| * (path.induced univ).cap i)
        (fun i _ => mul_nonneg (abs_nonneg _) ((path.induced univ).nonneg i)) (mem_univ 1))
      simp only [mem_leaves] at one h2
      norm_num [cross,induced,path,one,h2]
    linarith only [budget,edge,lo,t]
  intro zero
  have e := h.across (.inl 0)
  have sn := h.across (.inr (sink,0))
  have src := (le_abs_self _).trans (h.feasible (.inr (source,0)))
  have root := (le_abs_self _).trans (h.feasible (.inr (none,0)))
  have no := h.sep.2
  norm_num [Network.attach,stars,spokes,source,trimSource,supply,deg,φ,ε] at src
  simp only [mem_leaves] at zero h1
  norm_num [Network.attach,induced,path,cross,zero,h1,ε] at e
  norm_num [Network.attach,cross,zero,no,stars,spokes,trimSink,deg,φ,ε,γ,R,
    sink] at sn root
  obtain ⟨q,eq⟩ := h.conserves
  have eq0 := congrFun eq (.inl 0)
  rw [attach_net,Fintype.sum_option,Fintype.sum_bool] at eq0
  norm_num [net,column,induced,path,Fin.sum_univ_succ,pair] at eq0
  linarith only [e,sn,src,root,eq0]
private abbrev U : Finset (Fin 4 ⊕ Option Bool) := univ
private theorem kept : (path.attach univ stars nn).Supported U :=
  fun _ _ => ⟨mem_univ _,mem_univ _⟩
private def center (i : Option Bool) : ↥U := ⟨.inr i,mem_univ _⟩

/-- Removing the absent edges and choosing a different fair pair cannot
save Claim B.2. Every admissible answer leaves vertex zero isolated. -/
theorem no_fair_answer :
    (∀ e, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ path.cap e = k) ∧
    (0 < ε ∧ ε ≤ 1) ∧ (0 < γ ∧ γ ≤ 1) ∧ 0 < φ ∧ 1 ≤ β ∧ R ⊆ univ ∧
    [id].IsChain (path.Step 1 1) ∧ path.BoundaryFlow id univ 4 ∧
    path.Compatible univ γ (path.trimSource id univ R ε φ)
      (path.trimSink id univ R φ) (levels id []) β ∧
    (∀ i, 0 < (core kept).cap i) ∧
    (∃ T j, (core kept).Fair (center source) (center sink) (1+ε) T j) ∧
    (∀ T j, (core kept).Fair (center source) (center sink) (1+ε) T j →
      ¬path.Delivers id univ (R ∪ leaves (T.image Subtype.val)) φ) := by
  refine ⟨?_,by norm_num [ε],by norm_num [γ,ε,φ],by norm_num [φ],le_max_left _ _,
    subset_univ _,by simp,path.initial_boundary id (by norm_num),compatible,core_pos kept,
    ⟨_,_,Fair.core kept (fair (by norm_num [ε]))⟩,?_⟩
  · intro e
    refine ⟨![1,2,16] e,?_⟩
    fin_cases e <;> norm_num [path]
  intro T j h d
  have no := outside h.pad
  simp at no
  have b := Absorbs.bound d {0}
  rw [deg] at b
  norm_num [masked,incident,degree,label_eq,column,cut,cross,induced,R,φ,path,
    Fin.sum_univ_succ,no] at b

end GraphAlgorithms.Congestion.DeliveryCheck
