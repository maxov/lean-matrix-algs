import RealRAM.FlatExpr

namespace RealRAM.Flat
noncomputable section
open Cslib.Program.ExecWithin
variable {w : ℕ}

def arms (x y : Block) : Block :=
  .branch .flag (.seq (.op .clear) x) y

theorem choose (m : Store w) (r : Reg) (clear : r.flag = false)
    (b : Bool) (x y : Block) (u : State w) (k : ℕ)
    (h : Fragment (if b then x else y) (m,r) u k) :
    Fragment (arms x y) (m,{r with flag := b}) u (k+2) := by
  have fld : {r with flag := false} = r := by simp [← clear]
  cases b
  · rw [fld]
    exact branch_neg (by exact clear) h
  · refine (branch_pos (by rfl) (T := 1+k) ?_).mono ?_
    · exact (primitive .clear (by simp [perform,fld])).seq h
    · omega

def spin (c : Bool) (r : Reg) (j n : ℕ) :=
  {r with idx := if c then j::r.idx else r.idx,fuel := n::r.fuel}

def cycle (c : Bool) (x : Block) : Block :=
  .seq (.loopUntil .done x) (.op (.leave c))

def guardBody (g x : Block) : Block :=
  .seq g (.branch .flag (.op .stop) (.seq x (.op (.advance false))))

theorem spin_enter (c : Bool) (m : Store w) (r : Reg) (n : ℕ) :
    Fragment (.op (.enter c)) (m,N r n) (m,spin c r 0 n) 1 := by
  apply primitive; rfl

variable {m u v : Store w} {r r' : Reg} {c : Bool} {x g : Block} {n j a b k : ℕ}

theorem exhausted (x : Block) (m : Store w) (r : Reg) (c : Bool) (j : ℕ) :
    Fragment (cycle c x) (m,spin c r j 0) (m,r) 2 := by
  apply seq (T₁ := 1) (T₂ := 1) (y := (m,spin c r j 0))
  · exact loopUntil_exit (by rfl)
  · apply primitive; cases c <;> rfl

private theorem parts {I : Cslib.Program.InstructionSet} {b c : Cslib.Program.Code I.Op I.Test}
    {m z : I.Data} {n : ℕ} (h : Cslib.Program.ExecWithin I (.seq b c) m z n) :
    ∃ t j k, Cslib.Program.ExecWithin I b m t j ∧ Cslib.Program.ExecWithin I c t z k ∧ j+k ≤ n := by
  obtain ⟨l,le,ex⟩ := h
  cases ex with
  | seq f g => exact ⟨_,_,_,f.within,g.within,le⟩

/-- Prepend a body execution to a certified suffix of the same loop. -/
theorem advance {s t z : State w} (h : check s.2 .done = false)
    (step : Fragment x s t a) (rest : Fragment (cycle c x) t z b) :
    Fragment (cycle c x) s z (a+b+2) := by
  unfold cycle at rest
  obtain ⟨_,_,_,loop,leave,le⟩ := parts rest
  exact ((loopUntil_iter h step loop).seq leave).mono (by omega)

theorem earlyExit (clear : r.flag = false)
    (tst : Fragment g (m,spin false r 0 (n+1))
      (m,{spin false r 0 (n+1) with flag := true}) a) :
    Fragment (cycle false (guardBody g x)) (m,spin false r 0 (n+1)) (m,r) (a+6) := by
  have stop : Fragment (.op .stop) (m,{spin false r 0 (n+1) with flag := true})
      (m,spin false r 0 0) 1 := by
    apply primitive
    simp [perform,spin,← clear]
  exact (advance (by rfl) (tst.seq (branch_pos (by rfl) stop))
    (exhausted _ m r false 0)).mono (by omega)

theorem continueBody (clear : r.flag = false)
    (tst : Fragment g (m,spin false r 0 (n+1))
      (m,{spin false r 0 (n+1) with flag := false}) a)
    (body : Fragment x (m,spin false r 0 (n+1)) (u,spin false r' 0 (n+1)) b) :
    Fragment (guardBody g x) (m,spin false r 0 (n+1)) (u,spin false r' 0 n) (a+(b+1+2)) := by
  have eq : {spin false r 0 (n+1) with flag := false} = spin false r 0 (n+1) := by
    simp [spin,← clear]
  rw [eq] at tst
  exact tst.seq (branch_neg clear (body.seq (primitive (.advance false) rfl)))

end
end RealRAM.Flat
