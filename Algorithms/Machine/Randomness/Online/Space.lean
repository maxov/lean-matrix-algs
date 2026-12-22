module
public import Algorithms.Machine.Randomness.Online.Contract
public import Algorithms.Machine.Randomness.Online.WordSpace
public import Algorithms.Machine.RAM.Clock
import CslibFrontier.Tactic.SuppCases

/-! Space on every prefix of a randomized program. Count changed cells
relative to the input as in the deterministic clock. The source has
private scratch and cannot write any algebraic RAM cell. -/
@[expose] public section
namespace RAMLib.Online.Flat
open Cslib GenericRAM.Algebraic
noncomputable section
variable {r n : ℕ} {s : Source} {p : Program r} {x y : State r}

def Move (s : Source) (p : Program r) (x y : State r) :=
  step s p x = .next y ∨ ∃ k j, step s p x = .draw k ∧ k j = y

theorem move_space (h : Move s p x y) :
    ∃ W : Finset ℕ, W.card ≤ 1 ∧ Frame Set.univ (↑W) x.2 y.2 := by
  have cpu (e : step s p x = match GenericRAM.step s.width (p.map erase) ⟨x.1,x.2⟩ with
      | .next b => .next (b.pc,b.data)
      | .halt u => .halt (u,x.2)
      | .fault => .fault) :
      ∃ W : Finset ℕ, W.card ≤ 1 ∧ Frame Set.univ (↑W) x.2 y.2 := by
    unfold Move at h
    rw [e] at h
    cases a : GenericRAM.step s.width (p.map erase) ⟨x.1,x.2⟩ with
    | next b =>
      simp [a] at h
      subst y
      have run : GenericRAM.Next s.width (p.map erase) ⟨x.1,x.2⟩ b := a
      exact Clock.prefix_space (Relation.RelatesInSteps.single run)
    | halt | fault => simp [a] at h
  cases hd : p[x.1]? with
  | none => apply cpu; simp only [step,hd]; cases GenericRAM.step s.width (p.map erase) ⟨x.1,x.2⟩ <;> rfl
  | some op =>
    cases op with
    | inl => apply cpu; simp only [step,hd]; cases GenericRAM.step s.width (p.map erase) ⟨x.1,x.2⟩ <;> rfl
    | inr dst =>
      unfold Move at h
      simp only [step,hd] at h
      split at h
      · simp at h
        obtain ⟨j,rfl⟩ := h
        exact ⟨∅,by simp,fun i hi => False.elim (hi trivial),fun _ _ => rfl⟩
      simp at h

def Space (s : Source) (p : Program r) (x : State r) (fuel cells : ℕ) :=
  ∀ j ≤ fuel, ∀ y, Relation.RelatesInSteps (Move s p) x y j →
    ∃ W : Finset ℕ, W.card ≤ cells ∧ Frame Set.univ (↑W) x.2 y.2

theorem prefix_space (path : Relation.RelatesInSteps (Move s p) x y n) :
    ∃ W : Finset ℕ, W.card ≤ n ∧ Frame Set.univ (↑W) x.2 y.2 := by
  induction path using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact ⟨∅,by simp,Frame.refl _⟩
  | hhead h _ ih =>
    obtain ⟨U,a,f⟩ := move_space h
    obtain ⟨V,b,g⟩ := ih
    exact ⟨U ∪ V,(Finset.card_union_le U V).trans (by omega),by simpa using f.union g⟩

theorem space (s : Source) (p : Program r) (x : State r) (fuel : ℕ) :
    Space s p x fuel fuel := by
  intro j le y path
  obtain ⟨W,bound,f⟩ := prefix_space path
  exact ⟨W,bound.trans le,f⟩

end
end RAMLib.Online.Flat

namespace RAMLib.Online
open Cslib WordRAM
noncomputable section

variable {r : ℕ} {s : Source} {p : Flat.Program r} {x : Flat.State r}

/-- Both memories, including partial requests. Each new request starts
from the same private scratch. Registers and program counters are fixed. -/
def Workspace (s : Source) (p : Flat.Program r) (x : Flat.State r) (fuel cells : ℕ) :=
  ∃ main privateCells, main + privateCells ≤ cells ∧ Flat.Space s p x fuel main ∧
    ∀ j ≤ s.cost, ∀ z ∈ (runRand s.width ((Words.generate s.kind).program 0) j
      (.running ⟨0,Words.start 0 1 s.bits⟩)).support, ∀ y, WordSpace.data z = some y →
        WordSpace.Changed (Words.start 0 1 s.bits) y privateCells

theorem workspace (s : Source) (p : Flat.Program r) (x : Flat.State r) (fuel : ℕ) :
    Workspace s p x fuel (fuel+s.cost) := by
  refine ⟨fuel,s.cost,le_rfl,Flat.space s p x fuel,?_⟩
  intro j le z hz y e
  obtain ⟨d,hd,U,bound,f⟩ := WordSpace.space hz e
  change some (Words.start 0 1 s.bits) = some d at hd
  cases hd
  exact ⟨U,bound.trans le,f⟩

theorem queries (s : Source) (p : Flat.Program r) (x : Flat.State r) (fuel : ℕ) :
    ∀ z ∈ (Meter.record (run (Flat.step s p) fuel x) 0).support,
      z.2 ≤ fuel/(s.cost+1)*s.calls := by
  intro z hz
  have mem : z.1 ∈ (run (Flat.step s p) fuel x).support := by
    rw [← Meter.erase (run (Flat.step s p) fuel x) 0]
    simp only [OracleComp.support,OracleComp.mem_supportWith_map_iff]
    exact ⟨z,hz,rfl⟩
  obtain ⟨time,digits,_⟩ := within _ _ _ _ mem
  have calls := metered _ _ _ _ _ hz
  rw [zero_add] at calls
  exact calls.trans (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    (digits.trans time)))

theorem Contract.space_mean {β : Type} {law : (β → ℝ) → ℝ} {rep : β → Flat.Exit r → Prop}
    {T Q B : ℕ} {δ : ℝ} (c : Contract (Flat.step s p) x law rep T Q B δ) (fuel : ℕ) :
    (run (Flat.step s p) fuel x).expectReal (fun a => (↑(a.time+s.cost):ℝ)) ≤ ↑(T+s.cost) := by
  simp only [Nat.cast_add,ProbComp.expectReal_add,ProbComp.expectReal_const]
  exact add_le_add (c.mean_time _) le_rfl

end
end RAMLib.Online
