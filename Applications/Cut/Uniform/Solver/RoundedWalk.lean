import Applications.Cut.Uniform.Rounding.Theory.Transport
import Applications.Cut.Uniform.Solver.WalkCall

/-! Both numerical branches on the same rounded inputs as the reference
controller. A failed power test and the computed medians certify an
update against the original draw, including both sources of error. -/
noncomputable section
namespace UniformCut.RAM.WalkCall
open MatrixAlgorithms RealCut Sides Work Observed Spectral CutCertificate
variable {n m p : ℕ} {G : GraphAlgorithms.Graph n m} {edges : ∀ e, G.src e ≠ G.dst e}
  (s : Plan (graph G edges))
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

private theorem input_bound {x y : Vec n} (room : bits n ≤ p)
    (size : ∀ i, |x i| ≤ cap p) (close : dot vs (fun i => y i - x i) (fun i => y i - x i) ≤ 1) :
    dot vs y y ≤ ((2:ℝ)^(p*13))^2 := by
  have each (i) : x i * x i ≤ cap p ^ 2 := by
    rw [←sq,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (size i) _
  have norm := total_mono vs each
  rw [total_const,count_list,List.length_finRange] at norm
  have len : (n:ℝ) ≤ 2^p := by exact_mod_cast (width n).le.trans (Nat.pow_le_pow_right (by decide) room)
  have raw : dot vs x x ≤ (2:ℝ)^(11*p) := by
    apply norm.trans
    apply (mul_le_mul_of_nonneg_left len (sq_nonneg _)).trans
    rw [Work.cap,←pow_mul,←pow_add,show 5*p*2+p=11*p by omega]
  have pos := (bits_pos n).trans_le room
  have one : (1:ℝ) ≤ 2^(11*p) := one_le_pow₀ (by norm_num)
  apply (sum_square (x := x) (y := fun i => y i - x i) (fun i => by ring)).trans
  calc
    _ ≤ 4 * 2^(11*p) := by linarith
    _ = (2:ℝ)^(2+11*p) := by rw [pow_add]; norm_num
    _ ≤ _ := by rw [←pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Branches.original (f : Vec n → Vec n)
    (ok : Branches (edges := edges) s p 13 f) (hn : 2 ≤ n) (hm : 0 < m)
    (density : m ≤ n^2) (room : bits n ≤ p) (box : Conditioning.Box vs es s.x s.lam)
    (d : Draw (Fin n)) (safe : ¬ Oversized (batch (Fin n) p) (cap p) d) :
    let ε := Tape.accuracy vs es (tolerance p)
    let z := Grid.snap vs (72*p) ε d
    let v := power f z.1
    let js := List.range (72*p)
    (∀ j, dot vs (z.2 j) (z.2 j) ≤ ((2:ℝ)^(p*13))^2) ∧
    (∀ J, (∀ i, i < J → ¬ Hit (edges := edges) s (v (i+1))) →
      dot vs (v J) (v J) ≤ ((2:ℝ)^(p*13))^2) ∧
    (∀ i, i < 6*p → Hit (edges := edges) s (v (i+1)) →
      ∃ Y : Side ℝ vs, Y.val = (SweepScan.choose vs es G.src G.dst s.x.c (factor vs)
        (v (i+1)) (Tape.sortDepth n m)).1 ∧ Persistent.SweepStep vs es G.src G.dst s.x (factor vs) Y) ∧
    ((∀ i, i < 6*p → ¬ Hit (edges := edges) s (v (i+1))) →
      ∃ (a : Miss vs es G.src G.dst s.x)
        (b : Batch vs es G.src G.dst s.x (estimate (edges := edges) s f js z.2)),
        a.g 0 = (fun i => d.1 i - Tape.mean vs d.1) ∧ a.steps = 6*p ∧
        a.τ ≤ tolerance p ∧ b.probes = js ∧ b.g = d.2) := by
  intro ε z v js
  have cnt (i : ℕ) : count ℝ (List.finRange i) = i := by simp [count,count_list]
  have np : 0 < count ℝ vs := by rw [cnt]; exact_mod_cast (show 0 < n by omega)
  have mp : 0 < count ℝ es := by rw [cnt]; positivity
  have len : 2 ≤ (vs).length := by simpa using hn
  obtain ⟨_,pos,tol,tiny,_⟩ := Conditioning.bit_bounds (b := 13) (B := 0) len mp
    (by rw [cnt,cnt]; exact_mod_cast density) (by simpa using room) le_rfl (by positivity)
  have small : Conditioning.absolute p ≤ ε/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact le_min tol tiny
  have ep : 0 < ε := by linarith
  have low : ε ≤ tolerance p := min_le_left _ _
  have top : (ε/2)^2 ≤ 1 := by
    have upper : tolerance p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    nlinarith
  have normal : dot vs (fun i => z.1 i - d.1 i) (fun i => z.1 i - d.1 i) ≤ (ε/2)^2 :=
    Grid.rounded_error_half vs ep d.1
  have probe (j) (hj : j < 72*p) :
      dot vs (fun i => z.2 j i - d.2 j i) (fun i => z.2 j i - d.2 j i) ≤ (ε/2)^2 := by
    simp only [z,Grid.snap,Grid.decode,Grid.encode,dite_eq_left hj]
    exact Grid.rounded_error_half vs ep (d.2 j)
  have start := input_bound (x := d.1) (y := z.1) room
    (fun i => le_of_not_gt (fun h => safe ⟨i,.inl h⟩)) (normal.trans top)
  have bound (j) : dot vs (z.2 j) (z.2 j) ≤ ((2:ℝ)^(p*13))^2 := by
    by_cases hj : j < 72*p
    · exact input_bound (x := d.2 j) room (fun i => le_of_not_gt
        (fun h => safe ⟨i,.inr ⟨j,List.mem_range.mpr hj,h⟩⟩)) ((probe j hj).trans top)
    simp only [z,Grid.snap,Grid.decode,dite_eq_right hj,dot]
    rw [total_zero vs _ (by simp)]
    exact sq_nonneg _
  obtain ⟨hit,miss⟩ := ok z.1 (6*p) z.2 js start bound
  refine ⟨bound,fun J past => ((ok z.1 J z.2 js start bound).2 past).1,hit,?_⟩
  intro failed
  obtain ⟨_,⟨a,ag,steps,atol⟩,b,bjs,bg,_,btol⟩ := miss failed
  let a' := Grid.transportMiss s len d.1 z.1 a (by rw [ag]; rfl) (atol.le.trans small) normal
  let b' := Grid.transportBatch s d.2 b (btol.le.trans small)
    ((Conditioning.probe np mp box).2 ε ep.le (min_le_right _ _))
    (fun j hj => by rw [bg]; rw [bjs] at hj; exact probe j (List.mem_range.mp hj))
  exact ⟨a',b',rfl,steps,low,bjs,rfl⟩

end UniformCut.RAM.WalkCall
