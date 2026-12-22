module
public import Algorithms.Machine.RAM.Targets
public import Algorithms.Machine.Randomness.Online.Assembly
public import Algorithms.Machine.Randomness.Online.Bound

/-! An assembled deterministic suffix consumes no more draws, including
on paths without a termination proof. This is needed when only the
high-probability event guarantees a successful CPU computation. -/
@[expose] public section
namespace RAMLib.Online.Flat
open Cslib GenericRAM.Algebraic
noncomputable section
variable {r i T H : ℕ} {s : Source} {p : Program r} {x : State r}

def Quiet (p : Program r) (i : ℕ) :=
  ∀ j, i ≤ j → ∀ a, p[j]? = some a → ∃ o, a = .inl o ∧ TargetsFrom i o

theorem quiet_cpu (a : Block r) (c : CPU r) (out : Fin r) :
    Quiet ((a.seq (.cpu c)).program out) a.size := by
  intro j le item get
  simp only [Block.program,Block.emit,zero_add, List.append_assoc] at get
  rw [List.getElem?_append_right (by simpa using le)] at get
  have mem := List.mem_of_getElem? get
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
    exact ⟨o,rfl,targetsFrom_assemble c le_rfl ho⟩
  exact ⟨_,List.mem_singleton.mp h,trivial⟩

theorem Quiet.step (quiet : Quiet p i) (le : i ≤ x.1) :
    match Flat.step s p x with
    | .next y => i ≤ y.1
    | .draw _ => False
    | _ => True := by
  unfold Flat.step
  cases eq : p[x.1]? with
  | none => simp [GenericRAM.step,eq]
  | some item =>
    obtain ⟨o,rfl,safe⟩ := quiet _ le _ eq
    have get : (p.map erase)[x.1]? = some o := by simp [eq,erase]
    cases h : GenericRAM.step s.width (p.map erase) ⟨x.1,x.2⟩ with
    | next y => exact safe.next (x := ⟨x.1,x.2⟩) get le h
    | halt _ | fault => trivial

theorem Quiet.requests (quiet : Quiet p i) (le : i ≤ x.1) :
    Bound (Flat.step s p) .requests x H T 0 := by
  refine ⟨le_rfl,fun t ht _ => ?_⟩
  induction t generalizing x with
  | zero => rw [Score.requests.zero rfl]
  | succ t ih =>
    have ok := quiet.step (s := s) le
    cases h : Flat.step s p x with
    | next y =>
      rw [h] at ok
      rw [Score.next _ h]
      simpa [Score.pay,Score.requests] using ih (x := y) ok (by omega) (by simp [Score.requests])
    | draw k => rw [h] at ok; contradiction
    | fault | halt _ => simp [Score.cost,run,h,timeout,ProbComp.expectReal_pure]

end
end RAMLib.Online.Flat
