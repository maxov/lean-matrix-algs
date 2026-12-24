import Algorithms.Solvers.SDP.Theory.Pattern

/-! The correlation SDP for maximum cut. Each stored ordered weight
contributes once when its endpoints are on opposite sides. To count an
undirected edge once, store it in one orientation or split its weight
between the two. Loops vanish. The output is a feasible SDP matrix. -/
namespace MatrixAlgorithms.SDP.MaxCut
open Ellipsoid Matrix Form Pattern
variable {n : ℕ}

def pattern (n : ℕ) : Pattern n :=
  ⟨fun i j => decide (i ≠ j),fun i j => by simp [ne_comm],1,cap n⟩

def objective (C : Block n ℚ) : Form (n*n) :=
  ∑ i, ∑ j, (C i j / 2) • (Form.const 1 - (pattern n).entry i j)

def solve (C : Block n ℚ) (ε : ℚ) : Option (Block n ℚ) :=
  let P := pattern n
  (System.maximize P.core (objective C).2 (cap n ^ 2) (1 / System.weight P.core) ε).map P.read

def Feasible (X : Block n ℝ) := X.PosSemidef ∧ ∀ i, X i i = 1

noncomputable def value (C : Block n ℚ) (X : Block n ℝ) :=
  ∑ i, ∑ j, (C i j:ℝ)/2 * (1-X i j)

def cut (C : Block n ℚ) (S : Finset (Fin n)) :=
  ∑ i, ∑ j, if i ∈ S ↔ j ∈ S then 0 else C i j

theorem objective_val (C : Block n ℚ) (x : Pattern.Array n ℝ) :
    val (objective C) x = value C ((pattern n).read x) := by
  simp only [objective,val_sum,val_smul,Rat.cast_div,Rat.cast_ofNat,val_sub,val_const,
    Rat.cast_one,val_entry,value]

theorem seed (n : ℕ) : System.Margin (pattern n).core 1 0 := by
  rw [Pattern.margin]
  have eq : (pattern n).read (0 : Pattern.Array n ℝ) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Pattern.read,pattern,Matrix.one_apply,h]
  rw [eq,one_smul,sub_self]
  exact ⟨PosSemidef.zero,fun i => by simp [pattern,cap]⟩

theorem recover {M : Block n ℝ} (h : Feasible M) : (pattern n).read (flatten M) = M := by
  apply read_flatten _ h.1
  intro i j e
  have eq : i = j := by simpa [pattern] using e
  simp [pattern,eq,h.2]

theorem lift {M : Block n ℝ} (h : Feasible M) :
    System.Feasible (pattern n).core (flatten M) := by
  rw [Pattern.feasible,recover h]
  have tr : M.trace ≤ (cap n:ℝ) := by simp [cap,Matrix.trace,h.2]
  exact ⟨h.1,fun _ => (entry_bound h.1 _ _).trans tr⟩

/-- Additive error relative to every real correlation matrix, including
for empty vertex sets and signed weights. -/
theorem solve_spec (C : Block n ℚ) {ε : ℚ} (ep : 0 < ε) :
    ∃ Q, solve C ε = some Q ∧ Feasible (Q.map (Rat.castHom ℝ)) ∧
      ∀ M, Feasible M → value C M ≤ value C (Q.map (Rat.castHom ℝ)) + ε := by
  let P := pattern n
  have outer : OuterBound (System.Feasible P.core) (((cap n ^ 2 : ℚ)):ℝ) := by
    simpa only [Rat.cast_pow,pow_two,P,pattern,Rat.cast_mul] using P.outer
  obtain ⟨z,ok,good,best⟩ := System.maximize_margin P.core (objective C).2
    (pow_pos (cap_pos n) 2) zero_lt_one ep outer (by simpa using seed n : System.Margin P.core ((1:ℚ):ℝ) 0)
  refine ⟨P.read z,?_,?_⟩
  · simp only [solve,ok,P,Option.map_some]
  rw [←read_embed]
  refine ⟨⟨((P.feasible _).mp good).1,fun i => ?_⟩,fun M hM => ?_⟩
  · simp [P,Pattern.read,pattern]
  · have le := best (flatten M) (lift hM)
    have src := objective_val C (flatten M)
    rw [recover hM] at src
    have dst := objective_val C (embed z)
    unfold val at src dst
    exact le_trans src.ge ((add_le_add_right le _).trans_eq (by rw [←dst]; ring))

/-- The SDP gives an additive upper certificate on every cut. -/
theorem dominates (C : Block n ℚ) (S : Finset (Fin n)) :
    ∃ M, Feasible M ∧ value C M = (cut C S : ℝ) := by
  let v := fun i => if i ∈ S then (1:ℝ) else -1
  have pos : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  refine ⟨vecMulVec v v,⟨pos,fun i => ?_⟩,?_⟩
  · by_cases h : i ∈ S <;> simp [v,h,vecMulVec_apply]
  · simp only [value,cut,Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp [a,b,v,vecMulVec_apply] <;> ring

theorem upper_certificate (C : Block n ℚ) {ε : ℚ} (ep : 0 < ε) :
    ∃ Q, solve C ε = some Q ∧ Feasible (Q.map (Rat.castHom ℝ)) ∧
      ∀ S, (cut C S:ℝ) ≤ value C (Q.map (Rat.castHom ℝ)) + ε := by
  obtain ⟨Q,run,hQ,best⟩ := solve_spec C ep
  refine ⟨Q,run,hQ,fun S => ?_⟩
  obtain ⟨M,hM,cost⟩ := dominates C S
  rw [←cost]
  exact best M hM

end MatrixAlgorithms.SDP.MaxCut
