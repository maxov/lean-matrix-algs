module
public import Algorithms.Machine.Randomness.Online.Simulation.Compare
public import Algorithms.Machine.Randomness.Online.Tape

/-! A counted online loop simulates a sequence of specialized blocks.
Per-iteration setup is charged even when the original block is empty. -/
@[expose] public section
noncomputable section
namespace RAMLib.Online.Flat
open Cslib Cslib.GenericRAM.Algebraic
variable {s : Source} {r q : ℕ} {R : Data r → Data q → Prop}
    {p : Trial r} {z : Trial q} {i j H K B D L N M : ℕ} {a b : Block r} {c d : Block q}
    {x x' : Data r} {y y' : Data q}

theorem Sim.sequence {body : ℕ → Block r} {start n : ℕ} {init inc : CPU q}
    {f : GenericRAM.Cond real q} (A : ℕ → Data r → Data q → Prop)
    (beginLoop : ∀ x y, R x y → ∃ z, GenericRAM.ExecWithin s.width init y z M ∧ A 0 x z)
    (guard : ∀ i ≤ n, ∀ x y, A i x y → f.eval s.width y = some (decide (i < n)))
    (run : ∀ i < n, Sim s (A i) (body (start+i)) c D L)
    (tick : ∀ i < n, ∀ x y, A i x y → ∃ z, GenericRAM.ExecWithin s.width inc y z N ∧ A (i+1) x z)
    (done : ∀ x y, A n x y → R x y) :
    Sim s R (.sequence body start n) (.seq (.cpu init) (.loop f (.seq c (.cpu inc))))
      D (M+(n*(L+N+2)+2)) := by
  intro p z i j src dst H K B pos ok tail
  rw [Block.size,← Nat.add_assoc] at tail
  let loop := Block.loop f (.seq c (.cpu inc))
  let pc := j+(Block.cpu init).size
  have place : Placed s z.code pc loop := dst.right
  have rest (m a b : ℕ) (sum : a+m = n)
      (old : Placed s p.code b (.sequence body (start+a) m))
      (endPc : b+(Block.sequence body (start+a) m).size = i+(Block.sequence body start n).size) :
      Compare s (A a) p z H K (B+(m*(L+N+2)+2)) b pc := by
    induction m generalizing a b with
    | zero =>
      simp only [Nat.add_zero] at sum
      subst a
      simp only [Block.sequence,Block.size,Cslib.Program.Code.size,Nat.add_zero] at endPc
      subst b
      intro x y h
      have no := guard n le_rfl x y h
      simp only [lt_self_iff_false,decide_false] at no
      exact .delay (place.exit no) (by omega) (tail x y (done x y h))
    | succ m ih =>
      have lt : a < n := by omega
      rw [Block.sequence] at old endPc
      rw [Block.size,← Nat.add_assoc] at endPc
      have more := ih (a+1) (b+(body (start+a)).size) (by omega) old.right endPc
      have next : Compare s (A a) p z H K (B+(m*(L+N+2)+2)+1+N)
          (b+(body (start+a)).size) (pc+2+c.size) := by
        intro x y h
        obtain ⟨u,⟨k,le,ex⟩,ready⟩ := tick a lt x y h
        have back : Covers s p z H K (B+(m*(L+N+2)+2)+1) (b+(body (start+a)).size,x)
            (pc+2+(Block.seq c (.cpu inc)).size,u) :=
          .delay (.single place.back) (by omega) (more _ _ ready)
        rw [Block.size,← Nat.add_assoc (pc+2)] at back
        exact .delay (place.body.right.cpu ex) (by omega) back
      have first := run a lt old.left place.body.left pos ok next
      intro x y h
      have yes := guard a lt.le x y h
      simp only [decide_eq_true lt] at yes
      exact .delay (.single (place.enter yes)) (by rw [Nat.succ_mul]; omega) (first _ _ h)
  intro x y h
  obtain ⟨u,⟨k,le,ex⟩,ready⟩ := beginLoop x y h
  exact .delay (dst.left.cpu ex) (by omega) (rest n 0 i (Nat.zero_add _) src rfl x u ready)

end RAMLib.Online.Flat
