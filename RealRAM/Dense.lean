import RealRAM.Vector
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RealRAM.Dense
open Matrix Finset
noncomputable section

variable {m n k : ℕ} {s : Mem}
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- Row-major order, as in Mathlib's product equivalence. -/
def flat (A : Mat m n) : Vec (m*n) :=
  fun l => A l.divNat l.modNat

theorem cell {a : Bank} {A : Mat m n} (h : Holds a (flat A) s) (i : Fin m) (j : Fin n) :
    s.real a (j.val + n * i.val) = A i j := by
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  have hh : s.real a (e (i,j)) =
      A (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 := h _
  rw [e.symm_apply_apply] at hh
  exact hh

def cells := Addr.mul (header 0) (header 1)
def offset (width i j : Addr) := Addr.add j (.mul width i)

def add (a b out : Bank) := tabulate cells out (.add (.load a idx) (.load b idx))

theorem add_spec (a b out : Bank) (A B : Mat m n) (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n)
    (ha : Holds a (flat A) s) (hb : Holds b (flat B) s) :
    Triple (add a b out) (· = s) (fun t => Frame out s t ∧ Holds out (flat (A+B)) t)
      (6 + m*n * 9) := by
  refine tabulate_spec [] s cells out (.add (.load a idx) (.load b idx)) (flat (A+B))
    (congrArg₂ (· * ·) hm hn) ?_
  intro i t f eq
  exact congrArg₂ (· + ·) ((f.cell _ eq a).trans (ha i)) ((f.cell _ eq b).trans (hb i))

def scale (c a out : Bank) := tabulate cells out (.mul (.load c (.lit 0)) (.load a idx))

theorem scale_spec (c a out : Bank) (r : ℝ) (A : Mat m n)
    (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n) (hc : c ≠ out)
    (hr : s.real c 0 = r) (ha : Holds a (flat A) s) :
    Triple (scale c a out) (· = s) (fun t => Frame out s t ∧ Holds out (flat (r • A)) t)
      (6 + m*n * 9) := by
  refine tabulate_spec [] s cells out (.mul (.load c (.lit 0)) (.load a idx)) (flat (r • A))
    (congrArg₂ (· * ·) hm hn) ?_
  intro i t f eq
  change t.real c 0 * t.real a i = r * flat A i
  rw [f.real _ hc, hr, f.cell _ eq a, ha i]

def transIndex := offset (header 1) (.rem idx (header 0)) (.quot idx (header 0))

def trans (a out : Bank) :=
  tabulate (.mul (header 1) (header 0)) out (.load a transIndex)

theorem trans_spec (a out : Bank) (A : Mat m n) (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n)
    (ne : a ≠ out) (ha : Holds a (flat A) s) :
    Triple (trans a out) (· = s) (fun t => Frame out s t ∧ Holds out (flat Aᵀ) t)
      (6 + n*m * 17) := by
  refine tabulate_spec [] s (.mul (header 1) (header 0)) out (.load a transIndex) (flat Aᵀ)
    (congrArg₂ (· * ·) hn hm) ?_
  intro i t f _
  change t.real a (i.val / t.nat 0 0 + t.nat 0 1 * (i.val % t.nat 0 0)) = _
  rw [f.nat, hm, hn]
  exact cell (f.keep ne ha) i.modNat i.divNat

def traceCmd (a out : Bank) := reduceSum (header 0) out (.load a (offset (header 0) idx idx))

theorem trace_spec (a out : Bank) (A : Mat n n) (hn : s.nat 0 0 = n)
    (ne : a ≠ out) (ha : Holds a (flat A) s) :
    Triple (traceCmd a out) (· = s) (fun t => Frame out s t ∧ t.real out 0 = A.trace)
      (3 + (3 + n * 14)) := by
  refine reduce_spec s (header 0) out (.load a (offset (header 0) idx idx))
    (fun i => A i i) ?_ ?_
  · intro t f
    change t.nat 0 0 = n
    rw [f.nat, hn]
  intro i t f
  change t.real a (i.val + t.nat 0 0 * i.val) = _
  rw [f.nat, hn]
  exact cell (f.keep ne ha) i i

/-- Reduce one contiguous run of n summands per output. -/
def rowSum (rows width : Addr) (out : Bank) (x : Expr) :=
  zeros rows out ;; scatter (.mul rows width) out (.quot idx width) x

def rowTime (rows width : Addr) (m n : ℕ) (x : Expr) :=
  (rows.cost + 1 + m * 5) + scatterCost (.mul rows width) (m*n) (.quot idx width) x

theorem row_spec (e : Env) (s : Mem) (rows width : Addr) (out : Bank) (x : Expr)
    (w : Fin m → Fin n → ℝ)
    (size : ∀ t, Frame out s t → rows.eval e t = m ∧ width.eval e t = n ∧
      ∀ i, width.eval (i :: e) t = n)
    (read : ∀ (l : Fin (m*n)) t, Frame out s t → x.eval (l.val :: e) t = w l.divNat l.modNat) :
    Triple (rowSum rows width out x) (· = s)
      (fun t => Frame out s t ∧ Holds out (fun i => ∑ j, w i j) t) (rowTime rows width m n x) e := by
  apply (tabulate_spec e s rows out .zero (0 : Vec m) (size s (.refl _ _)).1 (fun _ _ _ _ => rfl)).bind
  rintro u ⟨fu, hu⟩
  have dim := size u fu
  apply (scatter_spec e u (.mul rows width) out (.quot idx width) x
    (fun l : Fin (m*n) => l.divNat) (fun l => w l.divNat l.modNat) 0
    (congrArg₂ (· * ·) dim.1 dim.2.1) hu ?_).post
  · rintro t ⟨ft, ht⟩
    refine ⟨fu.trans ft, fun i => ?_⟩
    let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
    let term := fun l => if i = (e.symm l).1 then w (e.symm l).1 (e.symm l).2 else 0
    have hh : t.real out i = 0 + ∑ l, term l := ht i
    rw [hh, zero_add, ← Equiv.sum_comp e term, Fintype.sum_prod_type]
    simp [term]
  intro l t ft
  have f := fu.trans ft
  refine ⟨?_, read l t f⟩
  change l.val / width.eval (l.val :: e) t = l.val / n
  rw [(size t f).2.2]

def mvTerm (a b : Bank) := Expr.mul (.load a idx) (.load b (.rem idx (header 1)))

theorem mulVec_spec (a b out : Bank) (A : Mat m n) (x : Vec n)
    (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n) (h₁ : a ≠ out) (h₂ : b ≠ out)
    (ha : Holds a (flat A) s) (hb : Holds b x s) :
    Triple (rowSum (header 0) (header 1) out (mvTerm a b)) (· = s)
      (fun t => Frame out s t ∧ Holds out (A *ᵥ x) t)
      (rowTime (header 0) (header 1) m n (mvTerm a b)) := by
  refine row_spec [] s (header 0) (header 1) out (mvTerm a b) (fun i j => A i j * x j) ?_ ?_
  · intro t f
    have r : t.nat 0 0 = m := by rw [f.nat, hm]
    have c : t.nat 0 1 = n := by rw [f.nat, hn]
    exact ⟨r, c, fun _ => c⟩
  intro l t f
  change t.real a l * t.real b (l.val % t.nat 0 1) = _
  rw [f.nat, hn, f.keep h₁ ha l]
  exact congrArg (flat A l * ·) (f.keep h₂ hb l.modNat)

def outputs := Addr.mul (header 0) (header 2)
def mmTerm (a b : Bank) : Expr :=
  let dst := Addr.quot idx (header 1)
  let j := Addr.rem idx (header 1)
  .mul (.load a (offset (header 1) (.quot dst (header 2)) j))
       (.load b (offset (header 2) j (.rem dst (header 2))))

theorem mul_spec (a b out : Bank) (A : Mat m n) (B : Mat n k)
    (hm : s.nat 0 0 = m) (hn : s.nat 0 1 = n) (hk : s.nat 0 2 = k)
    (h₁ : a ≠ out) (h₂ : b ≠ out) (ha : Holds a (flat A) s) (hb : Holds b (flat B) s) :
    Triple (rowSum outputs (header 1) out (mmTerm a b)) (· = s)
      (fun t => Frame out s t ∧ Holds out (flat (A*B)) t)
      (rowTime outputs (header 1) (m*k) n (mmTerm a b)) := by
  refine row_spec [] s outputs (header 1) out (mmTerm a b)
    (fun (ij : Fin (m*k)) j => A ij.divNat j * B j ij.modNat) ?_ ?_
  · intro t f
    have r : t.nat 0 0 * t.nat 0 2 = m*k := by rw [f.nat, hm, hk]
    have c : t.nat 0 1 = n := by rw [f.nat, hn]
    exact ⟨r, c, fun _ => c⟩
  intro l t f
  change t.real a (l.val % t.nat 0 1 + t.nat 0 1 * (l.val / t.nat 0 1 / t.nat 0 2)) *
    t.real b (l.val / t.nat 0 1 % t.nat 0 2 + t.nat 0 2 * (l.val % t.nat 0 1)) = _
  rw [f.nat, hn, hk]
  exact congrArg₂ (· * ·) (cell (f.keep h₁ ha) l.divNat.divNat l.modNat)
    (cell (f.keep h₂ hb) l.modNat l.divNat.modNat)

end
end RealRAM.Dense
