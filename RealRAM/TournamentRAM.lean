import MatrixAlgorithms.Banked.Vector
import MatrixAlgorithms.Tournament

/-! The input graph and all real data survive sorting. Natural banks
3 and 4 hold the permutation and inverse, 5 the tree, 6 a repair cursor. -/
namespace RealRAM.Tournament
open MatrixAlgorithms.Tournament
noncomputable section

variable {n k : ℕ} {s t u : Memory} {x : Keys}

structure Preserved (s t : Memory) : Prop where
  scalar : t.scalar = s.scalar
  nat : ∀ a, a < 3 → t.nat a = s.nat a

theorem Preserved.refl (s : Memory) : Preserved s s := ⟨rfl,fun _ _ => rfl⟩
theorem Preserved.trans (h : Preserved s t) (g : Preserved t u) : Preserved s u :=
  ⟨g.scalar.trans h.scalar, fun a ha => (g.nat a ha).trans (h.nat a ha)⟩

theorem Preserved.write (h : Preserved s t) {b : BankId} (hb : 3 ≤ b) (i j : ℕ) :
    Preserved s (t.writeNat b i j) := by
  refine ⟨h.scalar, fun a ha => ?_⟩
  simp [Memory.writeNat, ne_of_lt (lt_of_lt_of_le ha hb), h.nat a ha]

theorem Preserved.size (h : Preserved s t) (hn : s.nat 0 0 = n) : t.nat 0 0 = n := by
  rw [h.nat 0 (by decide),hn]

theorem Preserved.key (h : Preserved s t) (hx : s.scalar 1 = x) : t.scalar 1 = x := by
  rw [h.scalar,hx]

def left (i : NatExpr 1 true) := NatExpr.load 5 (.mul (.lit 2) i)
def right (i : NatExpr 1 true) := NatExpr.load 5 (.add (.mul (.lit 2) i) (.lit 1))

def matchAt (i : NatExpr 1 true) : Extended 1 :=
  let l := left i
  let r := right i
  .branch (.lt l (header 0))
    (.branch (.lt r (header 0))
      (.branch (.below (.load 1 r) (.load 1 l))
        (.storeNat 5 i r) (.storeNat 5 i l))
      (.storeNat 5 i l))
    (.storeNat 5 i r)

theorem match_spec (e : Env 1) (s : Memory) (i : NatExpr 1 true) (j : ℕ)
    (hn : s.nat 0 0 = n) (hx : s.scalar 1 = x) (hi : i.read e s = j) (hc : i.cost ≤ 6) :
    Hoare (matchAt i) (· = s)
      (· = s.writeNat 5 j (best n x (s.nat 5) j)) 80 e := by
  rintro t ht
  subst t
  simp only [matchAt, Code.run, NatExpr.eval, Test.eval, Usage.append, Test.read, ScalarExpr.read, left, right, header, NatExpr.read,
    hi, hx, hn, decide_eq_true_eq, best, pick, Test.cost, ScalarExpr.cost, NatExpr.cost]
  split_ifs <;> exact ⟨rfl, by dsimp only; omega⟩

def init : Extended 0 := Code.forRange (header 0) (.storeNat 5 (.add (header 0) idx) idx)

theorem init_spec (s : Memory) (hn : s.nat 0 0 = n) :
    Hoare init (· = s) (fun t => Preserved s t ∧ ∀ i, i < n → t.nat 5 (n+i) = i)
      (3 + n*8) := by
  let I := fun k t => Preserved s t ∧ ∀ i, i < k → t.nat 5 (n+i) = i
  apply Hoare.loop_const (header 0) n I 6
  · rintro t ht
    subst t
    exact ⟨hn, .refl _, by simp⟩
  intro k _ t ht
  refine ⟨?_,le_rfl⟩
  change I (k+1) (t.writeNat 5 (t.nat 0 0+k) k)
  rw [ht.1.size hn]
  refine ⟨ht.1.write (by decide) _ _, fun i hi => ?_⟩
  by_cases e : i = k
  · subst i; simp [Memory.writeNat]
  simp [Memory.writeNat, e, ht.2 i (by omega)]

def descending {d : ℕ} : NatExpr d true := NatExpr.sub (header 0) (.lit 1)
def buildTree := Code.forRange descending (matchAt (.sub descending idx))

def Built (s : Memory) (n : ℕ) (k : ℕ) (t : Memory) :=
  Preserved s t ∧ (∀ i, i < n → t.nat 5 (n+i) = i) ∧
    ∀ j, n-1-k < j → j < n → t.nat 5 j = best n (s.scalar 1) (t.nat 5) j

theorem build_spec (s : Memory) (hn : s.nat 0 0 = n) :
    Hoare buildTree (fun t => Preserved s t ∧ ∀ i, i < n → t.nat 5 (n+i) = i)
      (Built s n (n-1)) (5 + (n-1)*82) := by
  apply Hoare.loop_const descending (n-1) (Built s n) 80
  · intro t ht
    exact ⟨congrArg (· - 1) (ht.1.size hn), ht.1, ht.2, fun _ _ _ => by omega⟩
  intro k hk
  apply liftHoare
  rintro t ⟨p,leaves,old⟩
  let d := n-1-k
  have hd : (NatExpr.sub descending idx).read (RealRAM.push k emptyEnv) t = d := by
    change t.nat 0 0 - 1 - k = _
    rw [p.size hn]
  apply (match_spec (RealRAM.push k emptyEnv) t _ d (p.size hn) (p.key rfl) hd (by decide)).post
  rintro u hu
  subst u
  refine ⟨p.write (by decide) _ _, ?_, ?_⟩
  · intro i hi
    simp [Memory.writeNat, show n+i ≠ d by omega, leaves i hi]
  intro j hj jn
  simp only [Memory.writeNat,Function.update_self]
  rw [best_update _ _ _ _ (show j ≠ d/2 by omega)]
  by_cases e : j = d
  · subst j; rw [Function.update_self]
  rw [Function.update_of_ne e, old j (by omega) jn]

end
end RealRAM.Tournament
