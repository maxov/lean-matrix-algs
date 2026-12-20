import RealRAM.Rules

namespace RealRAM
noncomputable section

inductive Bank where
  | nat (b : ℕ)
  | scalar (b : ℕ)
  deriving DecidableEq

abbrev Region := Bank → Prop
def Region.union (W V : Region) : Region := fun b => W b ∨ V b
def scalarBank (b : ℕ) : Region := (· = .scalar b)

structure Frame (W : Region) (s t : Memory) : Prop where
  nat : ∀ b, ¬ W (.nat b) → t.nat b = s.nat b
  scalar : ∀ b, ¬ W (.scalar b) → t.scalar b = s.scalar b

variable {W V : Region} {s t u : Memory}

theorem Frame.refl (W : Region) (s : Memory) : Frame W s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.mono (h : Frame W s t) (le : ∀ b, W b → V b) : Frame V s t :=
  ⟨fun b hb => h.nat b (mt (le _) hb), fun b hb => h.scalar b (mt (le _) hb)⟩

theorem Frame.trans (h : Frame W s t) (k : Frame W t u) : Frame W s u :=
  ⟨fun b hb => (k.nat b hb).trans (h.nat b hb),
   fun b hb => (k.scalar b hb).trans (h.scalar b hb)⟩

theorem Frame.union (h : Frame W s t) (k : Frame V t u) : Frame (Region.union W V) s u :=
  (h.mono (V := Region.union W V) (fun _ => Or.inl)).trans (k.mono (fun _ => Or.inr))

theorem Frame.write (s : Memory) (b i : ℕ) (x : ℝ) :
    Frame (scalarBank b) s (s.write b i x) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro a h
  have ne : a ≠ b := fun e => h (congrArg Bank.scalar e)
  exact Function.update_of_ne ne _ _

theorem Frame.writeNat (s : Memory) (b i x : ℕ) :
    Frame (· = .nat b) s (s.writeNat b i x) := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro a h
  have ne : a ≠ b := fun e => h (congrArg Bank.nat e)
  exact Function.update_of_ne ne _ _

variable {ext : Bool} {d : ℕ}

/-- A conservative region inferred from syntax. Both arms contribute. -/
def Code.writes : {d : ℕ} → Code ext d → Region
  | _, .skip => fun _ => False
  | _, .store b _ _ => scalarBank b
  | _, .storeNat b _ _ => (· = .nat b)
  | _, .seq p q | _, .branch _ p q => Region.union p.writes q.writes
  | _, .forRange _ p => p.writes
  | _, .guardedLoop _ _ p | _, .block p => p.writes

theorem Code.frame (p : Code ext d) (e : Env d) (s : Memory) :
    Frame p.writes s (run p e s).value := by
  induction p generalizing s with
  | skip => exact .refl _ _
  | store => exact .write _ _ _ _
  | storeNat => exact .writeNat _ _ _ _
  | seq p q hp hq => exact (hp e s).union (hq e _)
  | block _ h => exact h emptyEnv s
  | branch t p q hp hq =>
    simp only [run, writes]
    split
    · exact (hp e s).mono fun _ => Or.inl
    · exact (hq e s).mono fun _ => Or.inr
  | forRange n p ih =>
    simp only [run, writes]
    generalize (n.eval e s).value = k
    induction k with
    | zero => exact .refl _ _
    | succ k h => exact h.trans (ih (push k e) _)
  | guardedLoop n t p ih =>
    simp only [run, writes]
    generalize (n.eval e s).value = k
    induction k generalizing s with
    | zero => exact .refl _ _
    | succ k h =>
      simp only [guarded]
      split
      · exact .refl _ _
      · exact (ih e s).trans (h _)

end
end RealRAM
