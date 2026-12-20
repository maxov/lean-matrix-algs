import GraphAlgorithms.Banked.SweepPrefix

namespace RealRAM.Sweep
noncomputable section
variable {n m : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s : Memory}

abbrev price (G : Graph n m) (π : Order n) (k : ℕ) := Cut.expansion G (pref π k)

/-- p stores a prefix length. Zero denotes the absence of a gap so far. -/
structure Leader (G : Graph n m) (x : Vec n) (π : Order n) (k p : ℕ) : Prop where
  valid : p ≠ 0 → Gap x π p
  best : ∀ j, j ≤ k → Gap x π j → p ≠ 0 ∧ price G π p ≤ price G π j

variable {k p : ℕ}

theorem Leader.miss (h : Leader G x π k p) (skip : ¬ Gap x π (k+1)) :
    Leader G x π (k+1) p := by
  refine ⟨h.valid, fun j hj g => h.best j ?_ g⟩
  have : j ≠ k+1 := by rintro rfl; contradiction
  omega

theorem Leader.take (h : Leader G x π k p) (g : Gap x π (k+1))
    (improve : p = 0 ∨ price G π (k+1) < price G π p) :
    Leader G x π (k+1) (k+1) := by
  refine ⟨fun _ => g, fun j hj gj => ⟨by omega, ?_⟩⟩
  rcases lt_or_eq_of_le hj with lt|rfl
  · obtain ⟨ne, le⟩ := h.best j (by omega) gj
    exact (improve.resolve_left ne).le.trans le
  · exact le_rfl

theorem Leader.stay (h : Leader G x π k p)
    (ne : p ≠ 0) (le : price G π p ≤ price G π (k+1)) :
    Leader G x π (k+1) p := by
  refine ⟨h.valid, fun j hj gj => ?_⟩
  rcases lt_or_eq_of_le hj with lt|rfl
  · exact h.best j (by omega) gj
  · exact ⟨ne, le⟩

theorem Costs.put (h : Costs G x π s) (v : ℕ) : Costs G x π (s.writeNat 5 0 v) := by
  refine ⟨⟨⟨?_, ?_, fun i => ?_, fun i => ?_, h.graph.weight⟩, h.scores,
    fun i => ?_, fun i => ?_⟩, h.cost⟩ <;>
    simp [Memory.writeNat, h.graph.vertices, h.graph.edges, h.graph.src, h.graph.dst, h.vertex, h.rank]

def nextLen : NatExpr 1 true := NatExpr.add idx (.lit 1)
def winner {d : ℕ} : NatExpr d true := NatExpr.load 5 (.lit 0)
def save := Code.storeNat 5 (.lit 0) nextLen

def score (i : NatExpr 1 true) : ScalarExpr 1 true :=
  .div (.load 3 i) (.min (.cast i) (.cast (.sub (header 0) i)))

def gapTest := Test.below (.load 1 (.load 3 idx)) (.load 1 (.load 3 nextLen))
def emptyTest : Test 1 true := Test.lt winner (.lit 1)
def improveTest := Test.below (score nextLen) (score winner)

def consider : Extended 1 :=
  .branch gapTest (.branch emptyTest save (.branch improveTest save .skip)) .skip

theorem Costs.gap (h : Costs G x π s) (hk : k+1 < n) :
    gapTest.read (RealRAM.push k emptyEnv) s = true ↔ Gap x π (k+1) := by
  let i : Fin n := ⟨k, by omega⟩
  let j : Fin n := ⟨k+1, hk⟩
  change decide (s.scalar 1 (s.nat 3 i) < s.scalar 1 (s.nat 3 j)) = true ↔ _
  rw [decide_eq_true_eq, h.vertex, h.vertex, h.scores, h.scores]
  constructor
  · exact fun lt => ⟨i,j,rfl,rfl,lt⟩
  · rintro ⟨a,b,ha,hb,lt⟩
    have ea : a = i := Fin.ext (show a.val = k by omega)
    have eb : b = j := Fin.ext hb
    rwa [ea, eb] at lt

theorem Costs.score_eq (h : Costs G x π s) (a : NatExpr 1 true) (e : Env 1)
    (eq : a.read e s = p) (hp : p ≤ n) :
    (score a).read e s = price G π p := by
  change s.scalar 3 (a.read e s) / min (a.read e s : ℝ) ((s.nat 0 0 - a.read e s : ℕ) : ℝ) = _
  rw [eq, h.cost p hp, h.graph.vertices]
  simp [price, Cut.expansion, Cut.balance, card_pref π hp]

theorem Costs.improve (h : Costs G x π s) (hk : k+1 < n) (hp : s.nat 5 0 < n) :
    improveTest.read (RealRAM.push k emptyEnv) s = true ↔ price G π (k+1) < price G π (s.nat 5 0) := by
  change decide ((score nextLen).read (RealRAM.push k emptyEnv) s < (score winner).read (RealRAM.push k emptyEnv) s) = true ↔ _
  rw [decide_eq_true_eq, h.score_eq (p := k+1) nextLen (RealRAM.push k emptyEnv) rfl hk.le, h.score_eq (p := s.nat 5 0) winner (RealRAM.push k emptyEnv) rfl hp.le]

def State (G : Graph n m) (x : Vec n) (π : Order n) (k : ℕ) : Assertion :=
  fun s => Costs G x π s ∧ Leader G x π k (s.nat 5 0)

theorem save_step (h : Costs G x π s) (take : Leader G x π (k+1) (k+1)) :
    State G x π (k+1) (save.run (RealRAM.push k emptyEnv) s).value := by
  refine ⟨h.put (k+1), ?_⟩
  change Leader G x π (k+1) ((s.writeNat 5 0 (k+1)).nat 5 0)
  simpa [Memory.writeNat] using take

theorem consider_spec (G : Graph n m) (x : Vec n) (π : Order n) (k : ℕ) (hk : k+1 < n) :
    Hoare consider (State G x π k) (State G x π (k+1)) 55 (RealRAM.push k emptyEnv) := by
  apply Hoare.branch (a := 45) (b := 0) gapTest
  · apply Hoare.branch (a := 5) (b := 40) emptyTest
    · rintro s ⟨⟨⟨c, h⟩, g⟩, z⟩
      have eq : s.nat 5 0 = 0 := by
        change decide (s.nat 5 0 < 1) = true at z
        rw [decide_eq_true_eq] at z
        omega
      exact ⟨save_step c (h.take ((c.gap hk).mp g) (Or.inl eq)), le_rfl⟩
    · apply Hoare.branch (a := 5) (b := 0) improveTest
      · rintro s ⟨⟨⟨⟨c, h⟩, g⟩, z⟩, imp⟩
        have ne : s.nat 5 0 ≠ 0 := by
          change decide (s.nat 5 0 < 1) = false at z
          simp at z
          omega
        have lt := (c.improve hk (h.valid ne).bounds.2).mp imp
        exact ⟨save_step c (h.take ((c.gap hk).mp g) (Or.inr lt)), le_rfl⟩
      · rintro s ⟨⟨⟨⟨c, h⟩, _⟩, z⟩, imp⟩
        have ne : s.nat 5 0 ≠ 0 := by
          change decide (s.nat 5 0 < 1) = false at z
          simp at z
          omega
        have le : price G π (s.nat 5 0) ≤ price G π (k+1) := by
          by_contra! bad
          have := (c.improve hk (h.valid ne).bounds.2).mpr bad
          rw [imp] at this; contradiction
        exact ⟨⟨c, h.stay ne le⟩, le_rfl⟩
  · rintro s ⟨⟨c, h⟩, missed⟩
    have miss : ¬ Gap x π (k+1) := by
      intro g
      have := (c.gap hk).mpr g
      rw [missed] at this; contradiction
    exact ⟨⟨c, h.miss miss⟩, le_rfl⟩

def selectGap : Extended 0 :=
  .storeNat 5 (.lit 0) (.lit 0) ;;
  .forRange (.sub (header 0) (.lit 1)) consider

theorem select_spec (G : Graph n m) (x : Vec n) (π : Order n) :
    Hoare selectGap (Costs G x π) (State G x π (n-1)) (3 + (5 + (n-1)*57)) := by
  have init : Hoare (ext := true) (.storeNat 5 (.lit 0) (.lit 0)) (Costs G x π) (State G x π 0) 3 := by
    intro s h
    refine ⟨⟨h.put 0, ?_⟩, le_rfl⟩
    change Leader G x π 0 ((s.writeNat 5 0 0).nat 5 0)
    simp only [Memory.writeNat, Function.update_self]
    exact ⟨fun h => False.elim (h rfl), fun j hj g => by have := g.bounds; omega⟩
  apply init.seq
  apply Hoare.loop_const _ (n-1) (State G x π) 55
  · intro s h
    exact ⟨congrArg (· - 1) h.1.graph.vertices, h⟩
  exact fun k hk => consider_spec G x π k (by omega)

end
end RealRAM.Sweep
