import RealRAM.Layouts
import MatrixAlgorithms.Banked.Vector

namespace RealRAM.VectorAdd
noncomputable section

abbrev Input := PairInput
abbrev Output := Packed

def sum (a : Input) : Output := ⟨a.n, a.x + a.y⟩
def budget (a : Input) := 3 + 9 * a.n

def placedBody (x y out : ℕ) : Cmd 1 :=
  .store out (.index 0) (.add (.load x (.index 0)) (.load y (.index 0)))

def placed (x y out : ℕ) : Program := .forRange (.load 0 (.lit 0)) (placedBody x y out)

def body : Cmd 1 := placedBody 1 2 3
def program : Program := .forRange (.load 0 (.lit 0)) body
def inputs := pairLayout 1 2 (by decide)
def outputs := vectorLayout 3
def writes := scalarBank 3

def invariant (a : Input) (s : Memory) (k : ℕ) (t : Memory) :=
  Frame writes s t ∧ ∀ j : Fin a.n, j.val < k → t.scalar 3 j = a.x j + a.y j

theorem afterK (a : Input) (s : Memory) (hs : inputs.holds a s) (k : ℕ) (hk : k ≤ a.n) :
    let r := iterations (fun i => run body (push i emptyEnv)) s k
    invariant a s k r.value ∧ r.usage.steps = 9 * k ∧ r.usage.peakNat ≤ max a.n 3 := by
  induction k with
  | zero => exact ⟨⟨Frame.refl _ _, fun j h => by omega⟩, rfl, Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨⟨fr, prefixSum⟩, tm, pk⟩ := ih (by omega)
    let t := iterations (fun j => run body (push j emptyEnv)) s i
    let v := t.value.scalar 1 i + t.value.scalar 2 i
    change invariant a s (i+1) (t.value.write 3 i v) ∧ t.usage.steps + (7+2) = _ ∧
      max t.usage.peakNat (max (run body (push i emptyEnv) t.value).usage.peakNat (i+1)) ≤ _
    refine ⟨⟨fr.trans (.write _ _ _ _), ?_⟩, ?_, max_le pk (max_le ?_ (by omega))⟩
    · intro j hj
      rw [read_write]
      split
      next h =>
        subst i
        unfold v t
        rw [fr.scalar 1 (by simp [writes,scalarBank]), fr.scalar 2 (by simp [writes,scalarBank]),
          hs.2.1 j, hs.2.2 j]
      next h => exact prefixSum j (by omega)
    · unfold t
      rw [tm, Nat.mul_succ]
    · change max (max i (max (max 1 i) (max 2 i))) 3 ≤ max a.n 3
      omega

theorem exactRun (a : Input) (s : Memory) (hs : inputs.holds a s) :
    let r := run program emptyEnv s
    invariant a s a.n r.value ∧ r.usage.steps = budget a ∧ r.usage.peakNat ≤ max a.n 3 := by
  let f := fun i => run body (push i emptyEnv)
  obtain ⟨inv, tm, pk⟩ := afterK a s hs a.n le_rfl
  change invariant a s a.n (iterations f s (s.nat 0 0)).value ∧
    3 + (iterations f s (s.nat 0 0)).usage.steps = budget a ∧
    max (max (max 0 (max 0 (s.nat 0 0))) 0)
      (iterations f s (s.nat 0 0)).usage.peakNat ≤ max a.n 3
  rw [hs.1]
  exact ⟨inv, congrArg (3 + ·) tm, max_le (by omega) pk⟩

theorem implementationProof : Implements program inputs outputs (GraphOf sum) budget writes := by
  intro a s hs
  obtain ⟨⟨fr, v⟩, tm, _⟩ := exactRun a s hs
  exact ⟨⟨fr, _, rfl, (congrFun (fr.nat 0 (by simp [writes,scalarBank])) 0).trans hs.1,
    fun j => v j j.isLt⟩, tm.le⟩

def algorithm : Algorithm inputs outputs (GraphOf sum) budget writes :=
  ⟨program, implementationProof⟩

theorem computable : ComputableWithin inputs outputs (GraphOf sum) budget := algorithm.computable

theorem linear (L : Filter Input) :
    ComputableInO inputs outputs (GraphOf sum) L (fun a => a.n + 1) :=
  computable.bigO L _ 9 (fun a => by unfold budget; omega)

theorem undercharge (a : Input) (s : Memory) (hs : inputs.holds a s) :
    ¬ (run program emptyEnv s).usage.steps ≤ 2 + 9 * a.n := by
  rw [(exactRun a s hs).2.1]
  unfold budget
  omega

theorem noFreeAddition : ¬ ComputableWithin inputs outputs (GraphOf sum) (fun _ => 0) := by
  rintro ⟨_, ⟨p⟩⟩
  let a : Input := ⟨1, 0, 0⟩
  let s : Memory := ⟨fun _ _ => 1, fun b _ => if b = 3 then 1 else 0⟩
  have hs : inputs.holds a s := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨⟨_, y, rfl, out⟩, ht⟩ := p.correct a s hs
  rw [zeroSteps _ _ _ (Nat.eq_zero_of_le_zero ht)] at out
  have bad : (1 : ℝ) = 0 + 0 := out.2 ⟨0, by decide⟩
  simp at bad

/-- The two independent inputs require distinct banks. The destination
may alias either source because tabulation reads before overwriting. -/
def atBanks (x y out : ℕ) (ne : x ≠ y) :
    Algorithm (pairLayout x y ne) (vectorLayout out) (GraphOf sum) budget (scalarBank out) where
  program := placed x y out
  correct := by
    intro a s hs
    obtain ⟨⟨f,h⟩,tm⟩ := tabulate_spec (ext := false) emptyEnv s (.load 0 (.lit 0)) out
      (.add (.load x (.index 0)) (.load y (.index 0))) (a.x + a.y) hs.1
      (fun i t fr eq => congrArg₂ (· + ·) ((fr.cell i eq x).trans (hs.2.1 i))
        ((fr.cell i eq y).trans (hs.2.2 i))) s rfl
    refine ⟨⟨f.frame, _, rfl, ?_, h⟩, ?_⟩
    · change _ = a.n
      exact (congrFun (congrFun f.nat 0) 0).trans hs.1
    · change _ ≤ 3 + 9 * a.n
      rw [Nat.mul_comm 9]
      exact tm

def intermediate (a : Input) : Input := ⟨a.n, a.x + a.y, a.y⟩

def first : Algorithm inputs (pairLayout 3 2 (by decide)) (GraphOf intermediate) budget writes :=
  algorithm.view _ _ (by
    rintro a _ s t hs fr rfl ht
    refine ⟨_, rfl, ht.1, ht.2, fun i => ?_⟩
    rw [fr.scalar 2 (by simp [writes, scalarBank])]
    exact hs.2.2 i)

def twice (a : Input) : Output := ⟨a.n, fun j => a.x j + 2 * a.y j⟩

def twiceAlgorithm : Algorithm inputs (vectorLayout 4) (GraphOf twice)
    (fun a => 6 + 18 * a.n) (Region.union writes (scalarBank 4)) := by
  have eq : sum ∘ intermediate = twice := by
    funext a
    unfold Function.comp intermediate sum twice
    simp [two_mul, add_assoc, Pi.add_def]
  exact (((atBanks 3 2 4 (by decide)).comp first).view _ (GraphOf twice)
    (by rintro a y s t _ _ hy h; exact ⟨y, eq ▸ hy, h⟩)).mono
      (fun a => by simp [budget, intermediate]; omega)

theorem twiceComputable : ComputableWithin inputs (vectorLayout 4) (GraphOf twice)
    (fun a => 6 + 18 * a.n) := twiceAlgorithm.computable

theorem preserves (a : Input) (s : Memory) (h : inputs.holds a s) :
    let t := (run twiceAlgorithm.program emptyEnv s).value
    t.nat 0 = s.nat 0 ∧ t.scalar 2 = s.scalar 2 := by
  have f := (twiceAlgorithm.correct a s h).1.1
  exact ⟨f.nat _ (by simp [Region.union, writes, scalarBank]),
    f.scalar _ (by simp [Region.union, writes, scalarBank])⟩

end
end RealRAM.VectorAdd
