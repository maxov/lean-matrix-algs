import Applications.Cut.Nonuniform.Components.Scan

/-! Reset the scratch row, place its seed and grow the component. -/
namespace SC.Scores.Component
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic SC.Component
open MatrixAlgorithms.Dense

variable {n w r : ℕ} {s d : State} {C D : Fin n → Fin n → ℚ} {S : Finset (Fin n)}

def seed : Block :=
  .seq (.op (.copy 13 4)) <| .seq (alloc 13 2 14 1 8) <| .seq (.op (.copy 12 20)) mark

theorem seed_spec (x : Fin n) (h : Layout s w r C D) (idx : s.regs 20 = .inl x.val) :
    ∃ d, Exec w seed s d (1+((4*n+3)+(1+2))) ∧ Layout d w r C D ∧
      ArrayAt d w r (indicator {x}) := by
  have room := h.room
  have copy := exec_copy (dst := 13) h.ptr (show r < 2^w by omega)
  obtain ⟨a,run,_,_,_,all,fr⟩ := alloc_spec (s := s.set 13 (.inl r)) (ptr := 13)
    (len := 2) (limit := 14) (one := 1) (value := 8) (v := .inr 0)
    rfl h.size h.one h.zero room rfl (by decide) (by decide) (by decide)
  have b := h.keep copy.within (by decide) (fun _ _ => rfl)
  have live := b.keep run.within (by decide) (fun i hi =>
    fr.mem i (fun bad => hi.not_ge bad.1))
  have select := exec_copy (dst := 12) ((fr.reg 20 (by decide)).trans idx)
    (show x.val < 2^w by omega)
  have zero : ArrayAt a w r (indicator (∅ : Finset (Fin n))) :=
    ⟨room,fun i => (all i i.isLt).trans (by simp [indicator])⟩
  have v := live.keep select.within (by decide) (fun _ _ => rfl)
  obtain ⟨d,place,out,mem⟩ := mark_spec v (zero.keep rfl) x rfl
  exact ⟨d,copy.seq (run.seq (select.seq place)),v.keep place.within (by decide) mem,out⟩

def build : Block := .seq seed flood
def buildCost (n : ℕ) := 1+((4*n+3)+(1+2))+floodCost n

theorem build_spec (x : Fin n) (h : Layout s w r C D) (idx : s.regs 20 = .inl x.val) :
    ∃ d, ExecWithin w build s d (buildCost n) ∧ Layout d w r C D ∧
      ArrayAt d w r (indicator (capacityComponent C x)) := by
  obtain ⟨a,init,live,arr⟩ := seed_spec x h idx
  obtain ⟨d,run,hd,out⟩ := flood_spec x live arr
  exact ⟨d,init.within.seq run,hd,out⟩

theorem above (S : Finset (Fin n)) : rationalAbove (indicator S) 0 = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [rationalAbove,indicator,hi]

def weigh : Block := .seq build (.seq (.op (.const 13 (.rational 0))) count)

def weighCost (n : ℕ) := buildCost n+(1+(3+(n*n*(16+2)+2)))

theorem weigh_spec (x : Fin n) (h : Layout s w r C D) (idx : s.regs 20 = .inl x.val) :
    ∃ d, ExecWithin w weigh s d (weighCost n) ∧ Layout d w r C D ∧
      ArrayAt d w r (indicator (capacityComponent C x)) ∧
      d.regs 14 = .inr (rationalCutCost C (capacityComponent C x)) ∧
      d.regs 15 = .inr (rationalCutCost D (capacityComponent C x)) := by
  obtain ⟨a,init,live,arr⟩ := build_spec x h idx
  have zero := exec_zero (s := a) (dst := 13) (w := w)
  have pre := live.keep zero.within (by decide) (fun _ _ => rfl)
  obtain ⟨d,run,c,e⟩ := count_spec (pre.row (S := capacityComponent C x) (arr.keep rfl))
    (t := 0) rfl
  rw [above] at c e
  have fr := Frame.scratch run {10,11,12,14,15,19} (by decide)
  exact ⟨_,init.seq (zero.within.seq run),pre.keep run (by decide) (fun i _ => congrFun fr.mem_eq i),
    arr.keep fr.mem_eq,c,e⟩

end SC.Scores.Component
