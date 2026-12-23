module
public import Algorithms.Machine.Randomness.Online.Assembly
public import Algorithms.Machine.Randomness.Online.Bound
public import Algorithms.Foundations.Probability.Adaptive

/-! Compile a finite sequence of adaptive calls. A failed prefix is
charged only once, even when the remaining program can no longer run.
The distribution of each successful suffix depends on its actual state. -/
@[expose] public section
namespace RAMLib.Online
open Flat SC
noncomputable section
variable {r n pc H T k i : ℕ} {s : Source} {p : Program r} {x : Data r}
    {v : Score (Exit r)} {S Ω : Type} {a : S}

def Flat.Block.sequence (body : ℕ → Block r) : ℕ → ℕ → Block r
  | _,0 => .cpu .skip
  | i,n+1 => .seq (body i) (sequence body (i+1) n)

theorem Flat.Block.sequence_size {body : ℕ → Block r} {u : ℕ}
    (size : ∀ j, (body j).size ≤ u) : (Block.sequence body i n).size ≤ n*u := by
  induction n generalizing i with
  | zero => simp [Block.sequence,Block.size,Cslib.Program.Code.size]
  | succ n ih =>
    rw [Block.sequence,Block.size,Nat.succ_mul,Nat.add_comm (n*u)]
    exact Nat.add_le_add (size i) (ih (i := i+1))

theorem Bound.tape (body : ℕ → Block r) (law : S → DrawLaw Ω)
    (next : S → Ω → S) (check : S → Ω → Prop) (I : ℕ → S → Data r → Prop)
    (place : Placed s p pc (.sequence body i n)) (start : I i a x)
    (call : ∀ j b y offset, Placed s p offset (body j) → I j b y →
      ∀ U (g : Ω → ℝ), (∀ u, ¬ check b u → 1 ≤ g u) →
      (∀ u z, check b u → I (j+1) (next b u) z →
        Bound (step s p) v (offset+(body j).size,z) H U (g u)) →
      Bound (step s p) v (offset,y) H (k+U) ((law b).mean g))
    (f : (Fin n → Ω) → ℝ) (miss : ∀ t, ¬ During next check n a t → 1 ≤ f t)
    (done : ∀ t z, During next check n a t → I (i+n) (play next n a t) z →
      Bound (step s p) v (pc+(Block.sequence body i n).size,z) H T (f t)) :
    Bound (step s p) v (pc,x) H (n*k+T) ((DrawLaw.tape law next n a).mean f) := by
  induction n generalizing i pc a x with
  | zero =>
    rw [Nat.zero_mul,zero_add]
    exact done Fin.elim0 x trivial start
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*k),Nat.add_assoc]
    let L (u : Ω) := DrawLaw.tape law next n (next a u)
    let g (u : Ω) := (L u).mean fun t => f (Fin.cons u t)
    rw [Block.sequence] at place
    refine call i a x pc place.left start _ g ?_ ?_
    · intro u bad
      exact ((L u).const 1).symm.le.trans ((L u).mono (fun t =>
        miss (Fin.cons u t) (by simp [During,bad])))
    intro u z ok hz
    refine ih place.right hz (fun t => f (Fin.cons u t)) ?_ ?_
    · intro t bad
      exact miss (Fin.cons u t) (by simp [During,bad])
    · intro t y rest hy
      have valid : During next check (n+1) a (Fin.cons u t) := by simp [During,ok,rest]
      have final := done (Fin.cons u t) y valid
      simp only [play,Fin.cons_zero,Fin.tail_cons,Block.sequence,Block.size,
        Nat.add_assoc] at final ⊢
      exact final (by rw [show i+(n+1) = i+1+n by omega]; exact hy)

end
end RAMLib.Online
