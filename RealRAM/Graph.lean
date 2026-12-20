import RealRAM.Vector
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

namespace RealRAM
open Matrix Finset
noncomputable section

/-- One arbitrary orientation per undirected edge. Parallel edges, loops,
isolated vertices and zero conductances are permitted. -/
structure Graph (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n
  weight : Vec m
  nonneg : ∀ i, 0 ≤ weight i

namespace Graph
variable {n m : ℕ} (G : Graph n m)

def incidence : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (if j = G.src i then 1 else 0) - (if j = G.dst i then 1 else 0)

def lap : Matrix (Fin n) (Fin n) ℝ :=
  G.incidenceᵀ * (diagonal G.weight * G.incidence)

def flux (x : Vec n) : Vec m := fun i => G.weight i * (x (G.src i) - x (G.dst i))

def energy (x : Vec n) : ℝ := dotProduct x (G.lap *ᵥ x)

def seminorm (x : Vec n) : ℝ := Real.sqrt (G.energy x)

theorem incidence_apply (x : Vec n) (i : Fin m) :
    (G.incidence *ᵥ x) i = x (G.src i) - x (G.dst i) := by
  simp [mulVec, dotProduct, incidence, sub_mul, sum_sub_distrib, ite_mul]

def gather (d : Fin m → Fin n) (w : Vec m) : Vec n :=
  fun j => ∑ i, if j = d i then w i else 0

theorem transpose_apply (x : Vec m) :
    G.incidenceᵀ *ᵥ x = gather G.src x + gather G.dst (-x) := by
  ext j
  simp only [mulVec, dotProduct, Matrix.transpose_apply, incidence, of_apply, Pi.add_apply, gather,
    Pi.neg_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem lap_apply (x : Vec n) : G.lap *ᵥ x = G.incidenceᵀ *ᵥ G.flux x := by
  rw [lap, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  ext i
  rw [mulVec_diagonal, incidence_apply]
  rfl

theorem energy_eq (x : Vec n) :
    G.energy x = ∑ i, G.weight i * (x (G.src i) - x (G.dst i))^2 := by
  rw [energy, lap_apply, dotProduct_mulVec, vecMul_transpose]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [incidence_apply, flux]
  ring

theorem energy_nonneg (x : Vec n) : 0 ≤ G.energy x := by
  rw [energy_eq]
  exact sum_nonneg fun i _ => mul_nonneg (G.nonneg i) (sq_nonneg _)

theorem seminorm_sq (x : Vec n) : G.seminorm x ^ 2 = G.energy x :=
  Real.sq_sqrt (G.energy_nonneg x)

/-- Header cells 0,1 give n,m. Natural banks 1,2 are endpoints;
real bank 0 holds conductances. -/
structure Stored (s : Memory) : Prop where
  vertices : s.nat 0 0 = n
  edges : s.nat 0 1 = m
  src : ∀ i : Fin m, s.nat 1 i = (G.src i).val
  dst : ∀ i : Fin m, s.nat 2 i = (G.dst i).val
  weight : Holds 0 G.weight s

variable {G} {s t : Memory} {out : BankId}

theorem Stored.keep (h : G.Stored s) (f : ScalarFrame out s t) (hne : 0 ≠ out) : G.Stored t :=
  ⟨by rw [f.nat, h.vertices], by rw [f.nat, h.edges],
   fun i => by rw [f.nat, h.src i], fun i => by rw [f.nat, h.dst i], f.keep hne h.weight⟩

def leftAddr : NatExpr 1 true := NatExpr.load 1 idx
def rightAddr : NatExpr 1 true := NatExpr.load 2 idx
def delta (a : BankId) := ScalarExpr.sub (.load a leftAddr) (.load a rightAddr)
def current (a : BankId) := ScalarExpr.mul (.load 0 idx) (delta a)
def negative (x : ScalarExpr 1 true) := ScalarExpr.sub .zero x

theorem delta_eval (h : G.Stored s) {a : BankId} {x : Vec n} (hx : Holds a x s) (i : Fin m) :
    (delta a).read (RealRAM.push i.val emptyEnv) s = x (G.src i) - x (G.dst i) := by
  change s.scalar a (s.nat 1 i) - s.scalar a (s.nat 2 i) = _
  rw [h.src i, h.dst i, hx, hx]

theorem current_eval (h : G.Stored s) {a : BankId} {x : Vec n} (hx : Holds a x s) (i : Fin m) :
    (current a).read (RealRAM.push i.val emptyEnv) s = G.flux x i :=
  congrArg₂ (· * ·) (h.weight i) (delta_eval h hx i)

def applyIncidence (a out : BankId) := tabulate (header 1) out (delta a)

theorem incidence_spec (h : G.Stored s) {a : BankId} {x : Vec n}
    (hw : 0 ≠ out) (ha : a ≠ out) (hx : Holds a x s) :
    Hoare (applyIncidence a out) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (G.incidence *ᵥ x) t) (3 + m * 11) := by
  refine tabulate_spec emptyEnv s (header 1) out (delta a) _ h.edges ?_
  intro i t f _
  rw [incidence_apply]
  exact delta_eval (h.keep f hw) (f.keep ha hx) i

/-- Two passes simplify the frame proof. The output is cleared once. -/
def assemble (out : BankId) (x y : ScalarExpr 1 true) :=
  zeros (header 0) out ;;
  scatter (header 1) out leftAddr x ;;
  scatter (header 1) out rightAddr y

def assemblyTime (n m : ℕ) (x y : ScalarExpr 1 true) :=
  (3 + n * 5) + (scatterCost (header 1) m leftAddr x + scatterCost (header 1) m rightAddr y)

theorem assemble_spec (h : G.Stored s) (out : BankId) (x y : ScalarExpr 1 true) (u v : Vec m)
    (read : ∀ (i : Fin m) t, ScalarFrame out s t → x.read (RealRAM.push i.val emptyEnv) t = u i ∧ y.read (RealRAM.push i.val emptyEnv) t = v i) :
    Hoare (assemble out x y) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (gather G.src u + gather G.dst v) t)
      (assemblyTime n m x y) := by
  apply (zeros_spec s (header 0) out h.vertices).bind
  intro a ha
  have l := scatter_spec emptyEnv a (header 1) out leftAddr x G.src u 0
    (show a.nat 0 1 = m by rw [ha.1.nat, h.edges]) ha.2
    (fun i t f => ⟨show t.nat 1 i = _ by rw [f.nat, ha.1.nat, h.src i],
      (read i t (ha.1.trans f)).1⟩)
  apply l.bind
  intro b hb
  have f := ha.1.trans hb.1
  have start : Holds out (gather G.src u) b := fun j => by
    simpa [gather] using hb.2 j
  apply (scatter_spec emptyEnv b (header 1) out rightAddr y G.dst v (gather G.src u)
    (show b.nat 0 1 = m by rw [f.nat, h.edges]) start
    (fun i t g => ⟨show t.nat 2 i = _ by rw [g.nat, f.nat, h.dst i],
      (read i t (f.trans g)).2⟩)).post
  exact fun _ ht => ⟨f.trans ht.1, ht.2⟩

def degree (G : Graph n m) := gather G.src G.weight + gather G.dst G.weight
def degrees (out : BankId) := assemble out (.load 0 idx) (.load 0 idx)

theorem degrees_spec (h : G.Stored s) (hw : 0 ≠ out) :
    Hoare (degrees out) (· = s) (fun t => ScalarFrame out s t ∧ Holds out G.degree t)
      ((3 + n * 5) + ((3 + m * 11) + (3 + m * 11))) :=
  assemble_spec h out (.load 0 idx) (.load 0 idx) G.weight G.weight
    fun i _ f => ⟨f.keep hw h.weight i, f.keep hw h.weight i⟩

def applyTranspose (a out : BankId) := assemble out (.load a idx) (negative (.load a idx))

theorem transpose_spec (h : G.Stored s) {a : BankId} {x : Vec m}
    (ha : a ≠ out) (hx : Holds a x s) :
    Hoare (applyTranspose a out) (· = s)
      (fun t => ScalarFrame out s t ∧ Holds out (G.incidenceᵀ *ᵥ x) t)
      ((3 + n * 5) + ((3 + m * 11) + (3 + m * 13))) := by
  rw [transpose_apply]
  refine assemble_spec h out (.load a idx) (negative (.load a idx)) x (-x) ?_
  intro i t f
  refine ⟨f.keep ha hx i, ?_⟩
  change (0 : ℝ) - t.scalar a i = -x i
  rw [f.keep ha hx i, zero_sub]

def applyLap (a out : BankId) := assemble out (current a) (negative (current a))
def lapTime (n m : ℕ) := (3 + n * 5) + ((3 + m * 19) + (3 + m * 21))

theorem lap_spec (h : G.Stored s) {a : BankId} {x : Vec n}
    (hw : 0 ≠ out) (ha : a ≠ out) (hx : Holds a x s) :
    Hoare (applyLap a out) (· = s) (fun t => ScalarFrame out s t ∧ Holds out (G.lap *ᵥ x) t)
      (lapTime n m) := by
  rw [lap_apply, transpose_apply]
  refine assemble_spec h out (current a) (negative (current a)) (G.flux x) (-G.flux x) ?_
  intro i t f
  have hc := current_eval (h.keep f hw) (f.keep ha hx) i
  refine ⟨hc, ?_⟩
  change (0 : ℝ) - (current a).read (RealRAM.push i.val emptyEnv) t = -G.flux x i
  rw [hc, zero_sub]

def quadratic (a out : BankId) := reduceSum (header 1) out (.mul (current a) (delta a))

theorem quadratic_spec (h : G.Stored s) {a : BankId} {x : Vec n}
    (hw : 0 ≠ out) (ha : a ≠ out) (hx : Holds a x s) :
    Hoare (quadratic a out) (· = s) (fun t => ScalarFrame out s t ∧ t.scalar out 0 = G.energy x)
      (3 + (3 + m * 25)) := by
  rw [energy_eq]
  refine reduce_spec s (header 1) out (.mul (current a) (delta a)) _ ?_ ?_
  · intro t f
    change t.nat 0 1 = m
    rw [f.nat, h.edges]
  intro i t f
  have d := delta_eval (h.keep f hw) (f.keep ha hx) i
  change (current a).read (RealRAM.push i.val emptyEnv) t * (delta a).read (RealRAM.push i.val emptyEnv) t = _
  rw [current_eval (h.keep f hw) (f.keep ha hx) i, d, flux, pow_two, mul_assoc]

/-- Electrical energy of an edge flow with a separate resistance vector.
This also works with zero resistances and needs no reciprocals. -/
def flowEnergy (r a out : BankId) := reduceSum (header 1) out
  (.mul (.load r idx) (.mul (.load a idx) (.load a idx)))

theorem flowEnergy_spec (h : G.Stored s) {r a : BankId} {R f : Vec m}
    (hr : r ≠ out) (ha : a ≠ out) (hR : Holds r R s) (hf : Holds a f s) :
    Hoare (flowEnergy r a out) (· = s)
      (fun t => ScalarFrame out s t ∧ t.scalar out 0 = ∑ i, R i * (f i)^2)
      (3 + (3 + m * 15)) := by
  refine reduce_spec s (header 1) out (.mul (.load r idx) (.mul (.load a idx) (.load a idx)))
    (fun i => R i * (f i)^2) ?_ ?_
  · intro t g
    change t.nat 0 1 = m
    rw [g.nat, h.edges]
  intro i t g
  change t.scalar r i * (t.scalar a i * t.scalar a i) = R i * (f i)^2
  rw [g.keep hr hR i, g.keep ha hf i, pow_two]

end Graph
end
end RealRAM

theorem RealRAM.Graph.Stored.unique {n m : ℕ} {s : RealRAM.Memory} {G H : RealRAM.Graph n m}
    (g : G.Stored s) (h : H.Stored s) : G = H := by
  have src : G.src = H.src := funext fun i => Fin.ext ((g.src i).symm.trans (h.src i))
  have dst : G.dst = H.dst := funext fun i => Fin.ext ((g.dst i).symm.trans (h.dst i))
  have wt := RealRAM.Holds.unique _ _ s g.weight h.weight
  cases G
  cases H
  congr
