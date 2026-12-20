import MatrixAlgorithms.Banked.Vector
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RealRAM.Dense
open Matrix Finset
noncomputable section
variable {depth : ℕ}

variable {m n k : ℕ} {s : Memory}
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- Row-major order, as in Mathlib's product equivalence. -/
def flat (A : Mat m n) : Vec (m*n) :=
  fun l => A l.divNat l.modNat

theorem cell {a : BankId} {A : Mat m n} (h : Holds a (flat A) s) (i : Fin m) (j : Fin n) :
    s.scalar a (j.val + n * i.val) = A i j := by
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  have hh : s.scalar a (e (i,j)) =
      A (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 := h _
  rw [e.symm_apply_apply] at hh
  exact hh

def cells {depth : ℕ} : NatExpr depth true := NatExpr.mul (header 0) (header 1)
def offset (width i j : NatExpr depth true) := NatExpr.add j (.mul width i)

def add (a b out : BankId) : Extended 0 := tabulate cells out (.add (.load a idx) (.load b idx))

theorem add_spec (a b out : BankId) (A B : Mat m n) (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n)
    (ha : Holds a (flat A) s) (hb : Holds b (flat B) s) :
    Hoare (add a b out) (· = s) (fun t => ScalarFrame out s t ∧ Holds out (flat (A+B)) t)
      (6 + m*n * 9) := by
  refine tabulate_spec emptyEnv s cells out (.add (.load a idx) (.load b idx)) (flat (A+B))
    (congrArg₂ (· * ·) hm hn) ?_
  intro i t f eq
  exact congrArg₂ (· + ·) ((f.cell _ eq a).trans (ha i)) ((f.cell _ eq b).trans (hb i))

def scale (c a out : BankId) : Extended 0 := tabulate cells out (.mul (.load c (.lit 0)) (.load a idx))

theorem scale_spec (c a out : BankId) (r : ℝ) (A : Mat m n)
    (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n) (hc : c ≠ out)
    (hr : s.scalar c 0 = r) (ha : Holds a (flat A) s) :
    Hoare (scale c a out) (· = s) (fun t => ScalarFrame out s t ∧ Holds out (flat (r • A)) t)
      (6 + m*n * 9) := by
  refine tabulate_spec emptyEnv s cells out (.mul (.load c (.lit 0)) (.load a idx)) (flat (r • A))
    (congrArg₂ (· * ·) hm hn) ?_
  intro i t f eq
  change t.scalar c 0 * t.scalar a i = r * flat A i
  rw [f.scalar _ hc, hr, f.cell _ eq a, ha i]

def transIndex : NatExpr 1 true := offset (header 1) (.rem idx (header 0)) (.quot idx (header 0))

def trans (a out : BankId) :=
  tabulate (.mul (header 1) (header 0)) out (.load a transIndex)

theorem trans_spec (a out : BankId) (A : Mat m n) (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n)
    (ne : a ≠ out) (ha : Holds a (flat A) s) :
    Hoare (trans a out) (· = s) (fun t => ScalarFrame out s t ∧ Holds out (flat Aᵀ) t)
      (6 + n*m * 17) := by
  refine tabulate_spec emptyEnv s (.mul (header 1) (header 0)) out (.load a transIndex) (flat Aᵀ)
    (congrArg₂ (· * ·) hn hm) ?_
  intro i t f _
  change t.scalar a (i.val / t.nat 0 0 + t.nat 0 1 * (i.val % t.nat 0 0)) = _
  rw [f.nat, hm, hn]
  exact cell (f.keep ne ha) i.modNat i.divNat

def traceCmd (a out : BankId) := reduceSum (header 0) out (.load a (offset (header 0) idx idx))

theorem trace_spec (a out : BankId) (A : Mat n n) (hn : s.nat 0 0 = n)
    (ne : a ≠ out) (ha : Holds a (flat A) s) :
    Hoare (traceCmd a out) (· = s) (fun t => ScalarFrame out s t ∧ t.scalar out 0 = A.trace)
      (3 + (3 + n * 14)) := by
  refine reduce_spec s (header 0) out (.load a (offset (header 0) idx idx))
    (fun i => A i i) ?_ ?_
  · intro t f
    change t.nat 0 0 = n
    rw [f.nat, hn]
  intro i t f
  change t.scalar a (i.val + t.nat 0 0 * i.val) = _
  rw [f.nat, hn]
  exact cell (f.keep ne ha) i i

/-- Reduce one contiguous run of n summands per output. -/
def rowSum (rows : NatExpr depth true) (width : ℕ) (out : BankId) (x : ScalarExpr (depth+1) true) :=
  zeros rows out ;; scatter (.mul rows (header width)) out (.quot idx (header width)) x

def rowTime (rows : NatExpr depth true) (width : ℕ) (m n : ℕ) (x : ScalarExpr (depth+1) true) :=
  (rows.cost + 1 + m * 5) + scatterCost (.mul rows (header width)) (m*n) (.quot idx (header width)) x

theorem row_spec (e : Env depth) (s : Memory) (rows : NatExpr depth true) (width : ℕ) (out : BankId) (x : ScalarExpr (depth+1) true)
    (w : Fin m → Fin n → ℝ)
    (size : ∀ t, ScalarFrame out s t → rows.read e t = m ∧ (header width).read e t = n ∧
      ∀ i, (header width).read (RealRAM.push i e) t = n)
    (read : ∀ (l : Fin (m*n)) t, ScalarFrame out s t → x.read (RealRAM.push l.val e) t = w l.divNat l.modNat) :
    Hoare (rowSum rows width out x) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (fun i => ∑ j, w i j) t) (rowTime rows width m n x) e := by
  apply (tabulate_spec e s rows out .zero (0 : Vec m) (size s (.refl _ _)).1 (fun _ _ _ _ => rfl)).bind
  rintro u ⟨fu, hu⟩
  have dim := size u fu
  apply (scatter_spec e u (.mul rows (header width)) out (.quot idx (header width)) x
    (fun l : Fin (m*n) => l.divNat) (fun l => w l.divNat l.modNat) 0
    (congrArg₂ (· * ·) dim.1 dim.2.1) hu ?_).post
  · rintro t ⟨ft, ht⟩
    refine ⟨fu.trans ft, fun i => ?_⟩
    let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
    let term := fun l => if i = (e.symm l).1 then w (e.symm l).1 (e.symm l).2 else 0
    have hh : t.scalar out i = 0 + ∑ l, term l := ht i
    rw [hh, zero_add, ← Equiv.sum_comp e term, Fintype.sum_prod_type]
    simp [term]
  intro l t ft
  have f := fu.trans ft
  refine ⟨?_, read l t f⟩
  change l.val / (header width).read (RealRAM.push l.val e) t = l.val / n
  rw [(size t f).2.2]

def mvTerm (a b : BankId) : ScalarExpr 1 true := ScalarExpr.mul (.load a idx) (.load b (.rem idx (header 1)))

theorem mulVec_spec (a b out : BankId) (A : Mat m n) (x : Vec n)
    (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n) (h₁ : a ≠ out) (h₂ : b ≠ out)
    (ha : Holds a (flat A) s) (hb : Holds b x s) :
    Hoare (rowSum (header 0) 1 out (mvTerm a b)) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (A *ᵥ x) t)
      (rowTime (header 0) 1 m n (mvTerm a b)) := by
  refine row_spec emptyEnv s (header 0) 1 out (mvTerm a b) (fun i j => A i j * x j) ?_ ?_
  · intro t f
    have r : t.nat 0 0 = m := by rw [f.nat, hm]
    have c : t.nat 0 1 = n := by rw [f.nat, hn]
    exact ⟨r, c, fun _ => c⟩
  intro l t f
  change t.scalar a l * t.scalar b (l.val % t.nat 0 1) = _
  rw [f.nat, hn, f.keep h₁ ha l]
  exact congrArg (flat A l * ·) (f.keep h₂ hb l.modNat)

def outputs : NatExpr 0 true := NatExpr.mul (header 0) (header 2)
def mmTerm (a b : BankId) : ScalarExpr 1 true :=
  let dst := NatExpr.quot idx (header 1)
  let j := NatExpr.rem idx (header 1)
  .mul (.load a (offset (header 1) (.quot dst (header 2)) j))
       (.load b (offset (header 2) j (.rem dst (header 2))))

theorem mul_spec (a b out : BankId) (A : Mat m n) (B : Mat n k)
    (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n) (hk : s.nat 0 2 = k)
    (h₁ : a ≠ out) (h₂ : b ≠ out) (ha : Holds a (flat A) s) (hb : Holds b (flat B) s) :
    Hoare (rowSum outputs 1 out (mmTerm a b)) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (flat (A*B)) t)
      (rowTime outputs 1 (m*k) n (mmTerm a b)) := by
  refine row_spec emptyEnv s outputs 1 out (mmTerm a b)
    (fun (ij : Fin (m*k)) j => A ij.divNat j * B j ij.modNat) ?_ ?_
  · intro t f
    have r : t.nat 0 0 * t.nat 0 2 = m*k := by rw [f.nat, hm, hk]
    have c : t.nat 0 1 = n := by rw [f.nat, hn]
    exact ⟨r, c, fun _ => c⟩
  intro l t f
  change t.scalar a (l.val % t.nat 0 1 + t.nat 0 1 * (l.val / t.nat 0 1 / t.nat 0 2)) *
    t.scalar b (l.val / t.nat 0 1 % t.nat 0 2 + t.nat 0 2 * (l.val % t.nat 0 1)) = _
  rw [f.nat, hn, hk]
  exact congrArg₂ (· * ·) (cell (f.keep h₁ ha) l.divNat.divNat l.modNat)
    (cell (f.keep h₂ hb) l.modNat l.divNat.modNat)

end
end RealRAM.Dense
