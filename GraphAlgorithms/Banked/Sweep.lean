import GraphAlgorithms.Banked.SweepSelect
import GraphAlgorithms.Banked.SweepMedian

/-! A two-sided sweep using an ascending order and its inverse. Only
strict gaps compete. The winning smaller side is materialized once. -/
namespace RealRAM.Sweep
noncomputable section
open Finset
variable {n m : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s : Memory}

/-- The suffix bit is one iff the vertex's rank is at least the prefix
length. Subtraction on address words truncates at zero. -/
def suffixBit : NatExpr 1 true := NatExpr.sub (.lit 1) (.sub winner (.load 4 idx))
def suffixOut := tabulate (header 0) 4 (.cast suffixBit)
def prefixOut := tabulate (header 0) 4 (.cast (.sub (.lit 1) suffixBit))
def flipTest : Test 0 true := Test.lt (header 0) (.add winner winner)
def reconstruct := Code.branch flipTest suffixOut prefixOut

theorem suffix_spec (h : Table G x π s) :
    Hoare suffixOut (· = s)
      (fun t => ScalarFrame 4 s t ∧ Holds 4 (Cut.indicator (pref π (s.nat 5 0))ᶜ) t) (3+n*12) := by
  refine tabulate_spec emptyEnv s (header 0) 4 (.cast suffixBit) _ h.graph.vertices ?_
  intro i t f _
  change ((1 - (t.nat 5 0 - t.nat 4 i) : ℕ) : ℝ) = _
  rw [f.nat, h.rank]
  unfold Cut.indicator
  simp only [mem_compl, mem_pref]
  split
  · rw [show 1 - (s.nat 5 0 - (π.symm i).val) = 1 by omega, Nat.cast_one]
  · rw [show 1 - (s.nat 5 0 - (π.symm i).val) = 0 by omega, Nat.cast_zero]

theorem prefix_spec (h : Table G x π s) :
    Hoare prefixOut (· = s)
      (fun t => ScalarFrame 4 s t ∧ Holds 4 (Cut.indicator (pref π (s.nat 5 0))) t) (3+n*14) := by
  refine tabulate_spec emptyEnv s (header 0) 4 (.cast (.sub (.lit 1) suffixBit)) _ h.graph.vertices ?_
  intro i t f _
  change ((1 - (1 - (t.nat 5 0 - t.nat 4 i)) : ℕ) : ℝ) = _
  rw [f.nat, h.rank]
  unfold Cut.indicator
  simp only [mem_pref]
  split
  · rw [show 1 - (1 - (s.nat 5 0 - (π.symm i).val)) = 1 by omega, Nat.cast_one]
  · rw [show 1 - (1 - (s.nat 5 0 - (π.symm i).val)) = 0 by omega, Nat.cast_zero]

def Result (G : Graph n m) (x : Vec n) : Assertion :=
  fun t => G.Stored t ∧ ∃ S, Best G x S ∧ (∃ μ, Median x μ ∧ BestAt G x μ S) ∧ Holds 4 (Cut.indicator S) t

theorem reconstruct_spec (sorted : Monotone (x ∘ π)) (nonconst : ∃ i j, x i < x j) :
    Hoare reconstruct (State G x π (n-1)) (Result G x) (9+(3+n*14)) := by
  have get (u : Memory) (h : State G x π (n-1) u) :
      Best G x (side π (u.nat 5 0)) ∧
        ∃ μ, Median x μ ∧ BestAt G x μ (side π (u.nat 5 0)) := by
    obtain ⟨k,hk⟩ := exists_gap sorted nonconst
    have bounds := hk.bounds
    have chosen := (h.2.best k (by omega) hk).1
    have gap := h.2.valid chosen
    have hb := best_of_min (G := G) sorted gap
      (fun j g => (h.2.best j (by have := g.bounds; omega) g).2)
    let z : Fin n := ⟨n/2,by omega⟩
    have hm := median_at sorted z rfl
    exact ⟨hb, _, hm, gap.threshold sorted z rfl, fun U hu => hb.2 U (hu.candidate hm)⟩
  refine (Hoare.branch (a := 3+n*12) (b := 3+n*14) (P := State G x π (n-1))
    (Q := Result G x) (e := emptyEnv) (p := suffixOut) (q := prefixOut) flipTest ?_ ?_).mono ?_
  · rintro u ⟨h,ht⟩
    have out := suffix_spec h.1.toTable u rfl
    have hb := get u h
    change decide (u.nat 0 0 < u.nat 5 0 + u.nat 5 0) = true at ht
    rw [decide_eq_true_eq, h.1.graph.vertices] at ht
    rw [side, ite_eq_left ht] at hb
    exact ⟨⟨h.1.graph.keep out.1.1 (by decide),_,hb.1,hb.2,out.1.2⟩,out.2⟩
  · rintro u ⟨h,ht⟩
    have out := prefix_spec h.1.toTable u rfl
    have hb := get u h
    change decide (u.nat 0 0 < u.nat 5 0 + u.nat 5 0) = false at ht
    rw [decide_eq_false_iff_not, h.1.graph.vertices] at ht
    rw [side, ite_eq_right ht] at hb
    exact ⟨⟨h.1.graph.keep out.1.1 (by decide),_,hb.1,hb.2,out.1.2⟩,out.2⟩
  · change 9 + max (3+n*12) (3+n*14) ≤ _
    omega

def scan := difference ;; fill ;; selectGap ;; reconstruct
def scanTime (n m : ℕ) := 35 + 87*n + 60*m

/-- The algorithm never writes a median or its thresholds to memory.
Strict gaps implicitly enumerate them, including both signs. -/
theorem scan_signed_spec (G : Graph n m) (x : Vec n) (π : Order n)
    (sorted : Monotone (x ∘ π)) (nonconst : ∃ i j, x i < x j) :
    Hoare scan (fun s => G.Stored s ∧ Holds 1 x s ∧
      (∀ i : Fin n, s.nat 3 i = (π i).val) ∧ (∀ i : Fin n, s.nat 4 i = (π.symm i).val))
      (Result G x) (scanTime n m) := by
  apply ((difference_spec G x π).seq ((fill_spec G x π).seq ((select_spec G x π).seq
    (reconstruct_spec sorted nonconst)))).weaken _ (fun _ h => h)
  · unfold scanTime
    omega
  · rintro u ⟨g,v,p,q⟩
    exact ⟨g,v,p,q⟩

theorem scan_spec (G : Graph n m) (x : Vec n) (π : Order n)
    (sorted : Monotone (x ∘ π)) (nonconst : ∃ i j, x i < x j) :
    Hoare scan (fun s => G.Stored s ∧ Holds 1 x s ∧
      (∀ i : Fin n, s.nat 3 i = (π i).val) ∧ (∀ i : Fin n, s.nat 4 i = (π.symm i).val))
      (fun t => ∃ S, Best G x S ∧ Holds 4 (Cut.indicator S) t) (scanTime n m) :=
  (scan_signed_spec G x π sorted nonconst).post fun _ h =>
    let ⟨_,S,b,_,out⟩ := h
    ⟨S,b,out⟩

/-- Uniform growth bound for the scan phase over arbitrary dimension families. -/
theorem scan_linear {α : Type} (L : Filter α) (vertices edges : α → ℕ) :
    Asymptotics.IsBigO L (fun a => (scanTime (vertices a) (edges a) : ℝ))
      (fun a => ((vertices a + edges a + 1 : ℕ) : ℝ)) := by
  apply bigO_of_le L 87
  intro a
  unfold scanTime
  omega

end
end RealRAM.Sweep
