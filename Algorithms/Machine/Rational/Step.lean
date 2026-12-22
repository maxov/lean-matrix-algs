module
public import Algorithms.Machine.Rational.Cast

/-! Reinterpret the same assembled instructions over ℚ. Agreement holds
at every program counter, including malformed code and faulting steps. -/
@[expose] public section
namespace RAMLib.Algebraic.Rational
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {r w : ℕ}

def lower : Instr real r → Instr (ordered ℚ) r
  | .op o => .op (op o)
  | .branch c t => .branch (test c) t
  | .jump t => .jump t
  | .halt i => .halt i

def state (s : State (ordered ℚ) r) : State real r := ⟨s.pc,data s.data⟩

def outcome : Outcome (ordered ℚ) r → Outcome real r
  | .next s => .next (state s)
  | .halt v => .halt (value v)
  | .fault => .fault

theorem eval_lower (w : ℕ) (o : Op real r) (s : Data (ordered ℚ) r) :
    o.eval w (data s) = ((op (L := ℚ) o).eval w s).map data := by
  simpa using op_eval w (op (L := ℚ) o) s

theorem test_lower (w : ℕ) (c : Cond real r) (s : Data (ordered ℚ) r) :
    c.eval w (data s) = (test (L := ℚ) c).eval w s := by
  simpa using test_eval w (test (L := ℚ) c) s

theorem continue_eq (w pc : ℕ) (s : Data (ordered ℚ) r) :
    Outcome.continue (M := real) w ⟨pc,data s⟩ =
      outcome (Outcome.continue w ⟨pc,s⟩) := by
  simp only [Outcome.continue,real,ordered,model]
  split <;> rfl

theorem agreement (w : ℕ) (p : Program real r) (s : State (ordered ℚ) r) :
    step w p (state s) = outcome (step w (p.map lower) s) := by
  have pc : real.validPC w (state s).pc = (ordered ℚ).validPC w s.pc := rfl
  unfold step
  rw [pc,List.getElem?_map]
  split
  · simp only [state]
    cases p[s.pc]? with
    | none => rfl
    | some i =>
      cases i with
      | jump => exact continue_eq ..
      | op o =>
        simp only [Option.map_some,lower,eval_lower]
        cases (op (L := ℚ) o).eval w s.data with
        | none => rfl
        | some x => exact continue_eq ..
      | branch c t =>
        simp only [Option.map_some,lower,test_lower]
        cases (test (L := ℚ) c).eval w s.data with
        | none => rfl
        | some b => exact continue_eq ..
      | halt i =>
        simp only [Option.map_some,lower,real,ordered,model,regs,fits]
        split <;> rfl
  · rfl

variable {p : Program real r} {s t : State (ordered ℚ) r} {n : ℕ}

theorem runs (h : Runs w (p.map lower) s t n) :
    Runs w p (state s) (state t) n := by
  induction h with
  | refl => exact .refl _
  | tail b c k _ step ih =>
    exact Relation.RelatesInSteps.tail _ _ _ _ ih ((agreement w p b).trans (congrArg outcome step))

theorem reflect {u : State real r} (h : Runs w p (state s) u n) :
    ∃ t, Runs w (p.map lower) s t n ∧ state t = u := by
  induction h with
  | refl => exact ⟨s,.refl _,rfl⟩
  | tail b c k _ next ih =>
    obtain ⟨t,run,rfl⟩ := ih
    unfold Next at next
    rw [agreement] at next
    cases e : step w (p.map lower) t with
    | next y =>
      rw [e] at next
      exact ⟨y,Relation.RelatesInSteps.tail _ _ _ _ run e,Outcome.next.inj next⟩
    | halt | fault => rw [e] at next; contradiction

theorem halt {v : ℕ ⊕ ℚ} :
    step w p (state s) = .halt (value v) ↔ step w (p.map lower) s = .halt v := by
  rw [agreement]
  cases step w (p.map lower) s <;> simp [outcome,injective.eq_iff]

theorem executes {v : ℕ ⊕ ℚ} :
    Executes w p (state s) (value v) n ↔ Executes w (p.map lower) s v n := by
  constructor
  · rintro ⟨_,_,h,endStep,rfl⟩
    obtain ⟨_,hr,rfl⟩ := reflect h
    exact ⟨_,_,hr,halt.mp endStep,rfl⟩
  · rintro ⟨_,_,h,endStep,rfl⟩
    exact ⟨_,_,runs h,halt.mpr endStep,rfl⟩

end
end RAMLib.Algebraic.Rational
end
