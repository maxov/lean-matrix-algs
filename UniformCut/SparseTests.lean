/-
  Sparse scan for the edge and boundary tests of the price game.

  Each level gives a vertex-to-part lookup table. A missing label means
  a part was omitted. A cut label belongs to only one level, so even
  identical cuts at different levels can carry different weights.
-/
import UniformCut.Final
import UniformCut.FiniteSum
import MatrixAlgorithms.Banked.Vector

noncomputable section
namespace UniformCut.SparseTests
open Sides CutCertificate

variable {V E L I A B : Type}

/-- Disjoint parts at each level, with a unique test index per listed part.
    Partitions can omit trivial or unused parts. -/
structure Layout (vs : List V) (is : List I) (test : I → Side ℝ vs)
    (ls : List L) (owner : L → V → Option I) : Prop where
  ndI : is.Nodup
  allI : ∀ i, i ∈ is
  ndL : ls.Nodup
  allL : ∀ l, l ∈ ls
  parts : ∃ level : I → L, ∀ l x i, owner l x = some i ↔ level i = l ∧ x ∈ (test i).val

variable {vs : List V} {es : List E} {src dst : E → V} {is : List I}
  {test : I → Side ℝ vs} {ls : List L} {owner : L → V → Option I}

private theorem length_flat (xs : List A) (f : A → List B) (k : ℕ) (b : ∀ x, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := b a
    omega

theorem tests_bound (g : Graph vs es src dst) (lay : Layout vs is test ls owner) :
    (RealCut.tests es is).length ≤ es.length + vs.length * ls.length := by
  let labels := fun l => vs.filterMap (owner l)
  have sub : is ⊆ ls.flatMap labels := by
    intro i _
    have ne : (test i).val ≠ [] := by
      intro eq
      have h := (test i).property.2.trans_le (bal_le_left ℝ vs _)
      rw [eq] at h
      simp [count, total] at h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨level,part⟩ := lay.parts
    exact List.mem_flatMap.mpr ⟨level i,lay.allL _,List.mem_filterMap.mpr
      ⟨x,g.allV _,(part _ _ _).mpr ⟨rfl,hx⟩⟩⟩
  have len := (List.subperm_of_subset lay.ndI sub).length_le.trans
    (length_flat ls labels vs.length (fun l => List.length_filterMap_le _ _))
  simp only [RealCut.tests,List.length_append,List.length_map]
  exact Nat.add_le_add_left (len.trans_eq (Nat.mul_comm _ _)) _

variable [DecidableEq I]

/-- Exactly the endpoint labels separated by this edge at this level. -/
def emit (a b : Option I) : List I := if a = b then [] else a.toList ++ b.toList

theorem emit_bound (a b : Option I) : (emit a b).length ≤ 2 := by
  unfold emit
  split
  · simp
  · cases a <;> cases b <;> simp

theorem emit_mem (a b : Option I) (i : I) :
    i ∈ emit a b ↔ ¬ (a = some i ↔ b = some i) := by
  unfold emit
  split
  · next h => simp [h]
  · rw [List.mem_append, Option.mem_toList, Option.mem_toList]
    grind

theorem emit_nodup (a b : Option I) : (emit a b).Nodup := by
  unfold emit
  split
  · simp
  · next h =>
    apply List.nodup_append.mpr
    refine ⟨by cases a <;> simp,by cases b <;> simp,?_⟩
    intro x hx y hy eq
    rw [Option.mem_toList] at hx hy
    exact h (hx.trans (eq ▸ hy.symm))

def row (src dst : E → V) (ls : List L) (owner : L → V → Option I)
    (e : E) : List (E ⊕ I) :=
  .inl e :: (ls.flatMap (fun l => emit (owner l (src e)) (owner l (dst e)))).map Sum.inr

theorem row_bound (src dst : E → V) (ls : List L) (owner : L → V → Option I) (e : E) :
    (row src dst ls owner e).length ≤ 1 + 2 * ls.length := by
  have h := length_flat ls (fun l => emit (owner l (src e)) (owner l (dst e))) 2
    (fun _ => emit_bound _ _)
  simp only [row, List.length_cons, List.length_map]
  omega

/-- Incidence stream, in edge order. No dense edge-by-cut table is needed. -/
def entries (es : List E) (src dst : E → V) (ls : List L) (owner : L → V → Option I) :
    List ((E ⊕ I) × E) :=
  es.flatMap (fun e => (row src dst ls owner e).map (fun j => (j,e)))

theorem entries_bound (es : List E) (src dst : E → V) (ls : List L)
    (owner : L → V → Option I) :
    (entries es src dst ls owner).length ≤ es.length * (1 + 2 * ls.length) := by
  apply length_flat
  intro e
  rw [List.length_map]
  exact row_bound _ _ _ _ e

private theorem row_nodup (lay : Layout vs is test ls owner) (src dst : E → V) (e : E) :
    (row src dst ls owner e).Nodup := by
  unfold row
  refine List.nodup_cons.mpr ⟨by simp, List.Nodup.map Sum.inr_injective ?_⟩
  obtain ⟨level,part⟩ := lay.parts
  have key (l : L) (i : I) (hi : i ∈ emit (owner l (src e)) (owner l (dst e))) :
      level i = l := by
    rw [emit_mem, part, part] at hi
    grind
  have h := lay.ndL
  clear lay
  induction ls with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨emit_nodup _ _,ih nd,?_⟩
    intro i hi j hj eq
    subst j
    obtain ⟨r,hr,hj⟩ := List.mem_flatMap.mp hj
    exact fresh (((key r i hj).symm.trans (key l i hi)) ▸ hr)

private theorem cut_mem (lay : Layout vs is test ls owner) (src dst : E → V) (e : E) (i : I) :
    Sum.inr i ∈ row src dst ls owner e ↔ ¬ (src e ∈ (test i).val ↔ dst e ∈ (test i).val) := by
  obtain ⟨level,part⟩ := lay.parts
  simp only [row, List.mem_cons, Sum.inr.injEq, reduceCtorEq, false_or, List.mem_map,
    exists_eq_right, List.mem_flatMap, emit_mem, part]
  constructor
  · rintro ⟨l,_,h⟩
    grind
  · intro h
    exact ⟨level i, lay.allL _, by simpa using h⟩

variable [DecidableEq V] [DecidableEq E]

/-- Indicator of a dense test-edge entry, used in the specification only. -/
def flag (src dst : E → V) (test : I → Side ℝ vs) : E ⊕ I → E → ℝ
  | .inl a, e => if a = e then 1 else 0
  | .inr i, e => mag (Current.incidence src dst (test i).val e)

open scoped Classical
private theorem row_flag (lay : Layout vs is test ls owner) (src dst : E → V)
    (e : E) (j : E ⊕ I) :
    (if j ∈ row src dst ls owner e then (1:ℝ) else 0) = flag src dst test j e := by
  cases j with
  | inl a => simp [row, flag]
  | inr i =>
    rw [if_congr (cut_mem lay src dst e i) rfl rfl]
    by_cases a : src e ∈ (test i).val <;> by_cases b : dst e ∈ (test i).val <;>
      norm_num [flag, Current.incidence, Current.indicator, a, b, mag]

omit [DecidableEq I] [DecidableEq V] [DecidableEq E] in
private theorem all_tests (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (j : E ⊕ I) : j ∈ RealCut.tests es is := by
  cases j with
  | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,g.allE _,rfl⟩)
  | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,lay.allI _,rfl⟩)

omit [DecidableEq I] [DecidableEq V] [DecidableEq E] in
private theorem test_nodup (g : Graph vs es src dst) (lay : Layout vs is test ls owner) :
    (RealCut.tests es is).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Nodup.map Sum.inl_injective g.ndE, List.Nodup.map Sum.inr_injective lay.ndI,?_⟩
  intro x hx y hy eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  contradiction

private theorem row_sum (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (e : E) (f : E ⊕ I → ℝ) :
    total (row src dst ls owner e) f =
      total (RealCut.tests es is) (fun j => flag src dst test j e * f j) := by
  let js := RealCut.tests es is
  let rs := row src dst ls owner e
  let pp := fun (a j : E ⊕ I) => (if a = j then (1:ℝ) else 0) * f j
  have left (a) : total js (pp a) = f a :=
    (Game.point js f a (test_nodup g lay)).trans (ite_eq_left (all_tests g lay a))
  have right (j) : total rs (fun a => pp a j) = flag src dst test j e * f j := by
    have h := Game.point rs (fun _ => f j) j (row_nodup lay src dst e)
    simp only [pp, eq_comm (a := j)] at h ⊢
    rw [h, ← row_flag lay src dst e j]
    split <;> simp_all only [one_mul,zero_mul,rs,ite_eq_left]
  calc
    _ = total rs (fun a => total js (pp a)) := by simp only [left]; rfl
    _ = total js (fun j => total rs (fun a => pp a j)) := total_swap rs js pp
    _ = _ := by simp only [right]; rfl

/-- Specify one scatter pass by its stream of writes. Repeated destinations
    and zero increments still contribute one update each. -/
def scatter [DecidableEq B] (xs : List A) (key : A → B) (amount : A → ℝ) :=
  let stream := xs.map (fun x => (key x, amount x))
  ((fun b => total stream (fun p => if b = p.1 then p.2 else 0)), stream.length)

theorem scatter_spec [DecidableEq B] (xs : List A) (key : A → B) (amount : A → ℝ) (b : B) :
    (scatter xs key amount).1 b =
      total xs (fun x => if b = key x then amount x else 0) :=
  total_map xs (fun x => (key x, amount x)) (fun p => if b = p.1 then p.2 else 0)

theorem scatter_cost [DecidableEq B] (xs : List A) (key : A → B) (amount : A → ℝ) :
    (scatter xs key amount).2 = xs.length := by simp [scatter]

section RAM
open RealRAM
variable {n : ℕ} {xs : List A} {key : A → B} {amount : A → ℝ} {s : Memory}

/-- Input to the accumulation kernel, after computing keys and increments.
    Natural bank 1 contains destination indices, real bank 1 the increments. -/
structure Stored (encode : B ≃ Fin n) (xs : List A) (key : A → B) (amount : A → ℝ)
    (s : Memory) : Prop where
  size : s.nat 0 0 = n
  entries : s.nat 0 1 = xs.length
  indices : ∀ i : Fin xs.length, s.nat 1 i = (encode (key (xs.get i))).val
  increments : Holds 1 (amount ∘ xs.get) s

def scatterRAM : Extended 0 :=
  zeros (header 0) 2 ;;
  RealRAM.scatter (header 1) 2 (.load 1 idx) (.load 1 idx)

variable [DecidableEq B] {encode : B ≃ Fin n}

/-- One loop handles capacities, scores and prices. Initialization is paid
    separately from the updates charged by the controller. -/
theorem scatterRAM_spec (h : Stored encode xs key amount s) :
    Hoare scatterRAM (· = s) (fun t => ScalarFrame 2 s t ∧
      Holds 2 ((scatter xs key amount).1 ∘ encode.symm) t)
      ((3 + n * 5) + (3 + (scatter xs key amount).2 * 11)) := by
  rw [scatter_cost]
  apply (zeros_spec s (header 0) 2 h.size).bind
  rintro u ⟨f, hu⟩
  apply (RealRAM.scatter_spec emptyEnv u (header 1) 2 (.load 1 idx) (.load 1 idx)
    (encode ∘ key ∘ xs.get) (amount ∘ xs.get) 0
    (show u.nat 0 1 = xs.length by rw [f.nat, h.entries]) hu ?_).post
  · rintro t ⟨g, ht⟩
    refine ⟨f.trans g, fun j => ?_⟩
    rw [ht j, Function.comp_apply, scatter_spec, total_get]
    simp [Equiv.symm_apply_eq]
  intro i t g
  have fg := f.trans g
  change t.nat 1 i = _ ∧ t.scalar 1 i = _
  rw [fg.nat, h.indices i, fg.keep (by decide) h.increments i]
  exact ⟨rfl, rfl⟩

private theorem store_time (s : Memory) (count : NatExpr 0 true) (b : BankId) (dest : NatExpr 1 true) (x : ScalarExpr 1 true) :
    (Code.run (.forRange count (.store b dest x)) emptyEnv s).usage.steps =
      count.cost + 1 + count.read emptyEnv s * (dest.cost + x.cost + 1 + 2) := by
  simp only [Code.run, NatExpr.eval, Usage.append]
  apply congrArg (count.cost + 1 + ·)
  generalize count.read emptyEnv s = m
  induction m with
  | zero => simp [iterations]
  | succ m ih => rw [iterations, Nat.succ_mul]; exact congrArg (· + (dest.cost + x.cost + 1 + 2)) ih

/-- Exact execution time, including the header reads and loop control,
    relates the controller's update count to Real RAM instructions. -/
theorem scatterRAM_time (h : Stored encode xs key amount s) :
    (scatterRAM.run emptyEnv s).usage.steps = (3 + n * 5) + (3 + (scatter xs key amount).2 * 11) := by
  let t := ((zeros (header 0) 2).run emptyEnv s).value
  have ht : t.nat = s.nat := (zeros_spec s (header 0) 2 h.size s rfl).1.1.nat
  change ((zeros (header 0) 2).run emptyEnv s).usage.steps +
    ((RealRAM.scatter (header 1) 2 (.load 1 idx) (.load 1 idx)).run emptyEnv t).usage.steps = _
  rw [zeros, tabulate, RealRAM.scatter, store_time, store_time]
  change 3 + s.nat 0 0 * 5 + (3 + t.nat 0 1 * 11) = _
  rw [ht, h.size, h.entries, scatter_cost]

end RAM

private theorem expand (xs : List A) (f : A → List B) (g : B → ℝ) :
    total (xs.flatMap f) g = total xs (fun a => total (f a) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, CutCertificate.total_append, total, ih]

theorem stream_total (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (f : (E ⊕ I) × E → ℝ) :
    total (entries es src dst ls owner) f =
    total es (fun e => total (RealCut.tests es is) (fun j => flag src dst test j e * f (j,e))) := by
  unfold entries
  rw [expand]
  apply congrArg (total es)
  funext e
  rw [total_map]
  apply row_sum g lay

/-- One scatter into the test array computes all sums simultaneously. -/
theorem by_test (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (f : (E ⊕ I) × E → ℝ) (i : E ⊕ I) :
    (scatter (entries es src dst ls owner) Prod.fst f).1 i =
    total es (fun e => flag src dst test i e * f (i,e)) := by
  rw [scatter_spec, stream_total g lay]
  apply congrArg (total es)
  funext e
  have h := (Game.point (RealCut.tests es is) (fun j => flag src dst test j e * f (j,e))
    i (test_nodup g lay)).trans (ite_eq_left (all_tests g lay i))
  simpa only [ite_mul, mul_ite, zero_mul,mul_zero,one_mul] using h

/-- Change only the destination index to apply the transpose. -/
theorem by_edge (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (f : (E ⊕ I) × E → ℝ) (a : E) :
    (scatter (entries es src dst ls owner) Prod.snd f).1 a =
    total (RealCut.tests es is) (fun j => flag src dst test j a * f (j,a)) := by
  rw [scatter_spec, stream_total g lay]
  rw [total_swap es (RealCut.tests es is)
    (fun e j => flag src dst test j e * (if a = e then f (j,e) else 0))]
  apply congrArg (total (RealCut.tests es is))
  funext j
  have h := (Game.point es (fun e => flag src dst test j e * f (j,e))
    a g.ndE).trans (ite_eq_left (g.allE a))
  simpa only [ite_mul, mul_ite, zero_mul,mul_zero,one_mul] using h

/-- The capacity array is independent of the evolving weights. -/
def capacities (xs : List ((E ⊕ I) × E)) (u : E → ℝ) :=
  scatter xs Prod.fst (fun x => u x.2)

theorem boundary_capacity (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (u : E → ℝ) (i : I) :
    (capacities (entries es src dst ls owner) u).1 (.inr i) =
      Sides.cost es u src dst (test i).val := by
  exact by_test g lay (fun x => u x.2) (.inr i)

/-- Local coefficient for an emitted pair. Tests of individual edges use
    coefficient one. This needs only two lookups plus scalar arithmetic. -/
def coefficient (cap : E ⊕ I → ℝ) (u : E → ℝ) (x : (E ⊕ I) × E) : ℝ :=
  match x.1 with
  | .inl _ => 1
  | .inr _ => (cap x.1)⁻¹ * u x.2

theorem matrix (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (u : E → ℝ) (j : E ⊕ I) (e : E) :
    flag src dst test j e *
        coefficient (capacities (entries es src dst ls owner) u).1 u (j,e) =
      Persistent.tests vs es src dst u test j e := by
  cases j with
  | inl a =>
    simp [flag, coefficient, Persistent.tests, Game.tests]
  | inr i =>
    simp only [flag, coefficient, boundary_capacity g lay, Persistent.tests, Game.tests,
      Current.shares, Start.cut]
    ring

/-- The values z can be the inflated squared sketches. -/
def scores (xs : List ((E ⊕ I) × E)) (cap : E ⊕ I → ℝ) (u z : E → ℝ) :=
  scatter xs Prod.fst (fun x => coefficient cap u x * z x.2)

/-- The contribution of the test distribution before mixing with the base. -/
def prices (xs : List ((E ⊕ I) × E)) (cap : E ⊕ I → ℝ) (u : E → ℝ) (p : E ⊕ I → ℝ) :=
  scatter xs Prod.snd (fun x => p x.1 * coefficient cap u x)

theorem scores_eq (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (u z : E → ℝ) :
    let xs := entries es src dst ls owner
    (scores xs (capacities xs u).1 u z).1 =
      Pricing.score es (Persistent.tests vs es src dst u test) z := by
  dsimp only
  funext j
  unfold scores Pricing.score
  rw [by_test g lay]
  apply congrArg (total es)
  funext e
  rw [←mul_assoc, matrix g lay]

theorem prices_eq (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (u : E → ℝ) (p : E ⊕ I → ℝ) (e : E) :
    let xs := entries es src dst ls owner
    (prices xs (capacities xs u).1 u p).1 e =
      total (RealCut.tests es is) (fun j => p j * Persistent.tests vs es src dst u test j e) := by
  dsimp only
  unfold prices
  rw [by_edge g lay]
  apply congrArg (total (RealCut.tests es is))
  funext j
  rw [mul_left_comm, matrix g lay]

/-- Substitute the sparse pass into the actual update function, at any
    scale, for the exact weights and estimates chosen by that round. -/
theorem update_eq (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (u r : E → ℝ) (w : E ⊕ I → ℝ) (K : ℝ) :
    let xs := entries es src dst ls owner
    let z := fun e => Pricing.sketch (r e)
    Weights.step K w (scores xs (capacities xs u).1 u z).1 =
      Weights.step K w (Pricing.score es (Persistent.tests vs es src dst u test) z) :=
  congrArg (Weights.step K w) (scores_eq g lay u _)

/-- The sparse edge prices satisfy exactly the equation in a persistent call. -/
theorem price_iff (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (u base lam : E → ℝ) (p : E ⊕ I → ℝ) :
    let xs := entries es src dst ls owner
    (∀ e, lam e = (base e + (prices xs (capacities xs u).1 u p).1 e) / 2) ↔
    (∀ e, 2 * lam e = base e +
      total (RealCut.tests es is) (fun j => p j * Persistent.tests vs es src dst u test j e)) := by
  dsimp only
  apply forall_congr'
  intro e
  rw [prices_eq g lay]
  constructor <;> intro h <;> linarith

/-- The exact number of accumulator updates. Preprocessing computes all
    denominators once. Each call prices all edges. Only fast calls also
    accumulate test scores. This budget is independent of the values. -/
def writes (xs : List ((E ⊕ I) × E)) (u : E → ℝ)
    (p : ℕ → E ⊕ I → ℝ) (z : ℕ → E → ℝ) (calls fast : ℕ) : ℕ :=
  let cap := capacities xs u
  cap.2 +
    ((List.range calls).map (fun t => (prices xs cap.1 u (p t)).2)).sum +
    ((List.range fast).map (fun t => (scores xs cap.1 u (z t)).2)).sum

theorem writes_eq (xs : List ((E ⊕ I) × E)) (u : E → ℝ)
    (p : ℕ → E ⊕ I → ℝ) (z : ℕ → E → ℝ) (calls fast : ℕ) :
    writes xs u p z calls fast = (1 + calls + fast) * xs.length := by
  simp only [writes, capacities, prices, scores, scatter_cost]
  simp [Nat.add_mul, List.map_const']

omit [DecidableEq V] in
theorem writes_bound (es : List E) (src dst : E → V) (ls : List L)
    (owner : L → V → Option I) (u : E → ℝ)
    (p : ℕ → E ⊕ I → ℝ) (z : ℕ → E → ℝ) (calls fast : ℕ) (h : fast ≤ calls) :
    writes (entries es src dst ls owner) u p z calls fast ≤
      (1 + 2 * calls) * (es.length * (1 + 2 * ls.length)) := by
  rw [writes_eq]
  exact Nat.mul_le_mul (by omega) (entries_bound es src dst ls owner)

end UniformCut.SparseTests
