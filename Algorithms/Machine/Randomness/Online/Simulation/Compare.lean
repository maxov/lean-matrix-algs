module
public import Algorithms.Machine.Randomness.Online.Simulation.Clock

/-! Compare two programs at selected labels. The target has a multiplicative
slowdown and may also spend a fixed number of steps on setup. -/
@[expose] public section
noncomputable section
namespace RAMLib.Online.Flat
open Cslib Cslib.GenericRAM.Algebraic
variable {s : Source} {r q : ℕ} {R : Data r → Data q → Prop}
    {p : Trial r} {z : Trial q} {i j H K B D L N M : ℕ} {a b : Block r} {c d : Block q}
    {x x' : Data r} {y y' : Data q}

def Covers (s : Source) (p : Trial r) (z : Trial q) (H K B : ℕ) (x : State r) (y : State q) :=
  ∀ t, t ≤ H → ∀ u, K*t+B ≤ u → z.risk s u y ≤ p.risk s t x

def Compare (s : Source) (R : Data r → Data q → Prop) (p : Trial r) (z : Trial q)
    (H K B i j : ℕ) :=
  ∀ x y, R x y → Covers s p z H K B (i,x) (j,y)

/-- The terminal comparison must hold on every related pair of exit
states. The two programs may have different code after this fragment. -/
def Sim (s : Source) (R : Data r → Data q → Prop) (a : Block r) (c : Block q) (D L : ℕ) :=
  ∀ ⦃p : Trial r⦄ ⦃z : Trial q⦄ ⦃i j : ℕ⦄, Placed s p.code i a → Placed s z.code j c →
    ∀ ⦃H K B : ℕ⦄, 1 ≤ K → D ≤ K → Compare s R p z H K B (i+a.size) (j+c.size) →
      Compare s R p z H K (B+L) i j

namespace Covers
variable {u v : State r} {w l : State q}

theorem mono (h : Covers s p z H K B u w) (le : M ≤ H) (extra : B ≤ N) :
    Covers s p z M K N u w :=
  fun t ht a ha => h t (ht.trans le) a (by omega)

theorem fault (f : step s p.code u = .fault) : Covers s p z H K B u w :=
  fun t _ a _ => by rw [p.fault f]; apply Trial.le_one

theorem paths {m n : ℕ} (src : Path s p.code u v m) (dst : Path s z.code w l n)
    (clock : H ≤ M+m) (cost : n+N ≤ K*m+B) (tail : Covers s p z M K N v l) :
    Covers s p z H K B u w := by
  intro t ht a ha
  by_cases short : t < m
  · rw [p.short src short]; apply Trial.le_one
  have eq : K*t = K*(t-m)+K*m := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  rw [p.path src (by omega),z.path dst (by omega)]
  exact tail _ (by omega) _ (by omega)

theorem next (src : step s p.code u = .next v) (dst : step s z.code w = .next l)
    (clock : H ≤ M+1) (cost : 1+N ≤ K+B) (tail : Covers s p z M K N v l) :
    Covers s p z H K B u w :=
  paths (.single src) (.single dst) clock (by simpa) tail

theorem delay (dst : Path s z.code w l L) (cost : L+N ≤ B) (tail : Covers s p z H K N u l) :
    Covers s p z H K B u w :=
  paths (.refl _) dst le_rfl (by simpa) tail

end Covers

theorem Compare.mono (h : Compare s R p z H K B i j) (le : M ≤ H) (extra : B ≤ N) :
    Compare s R p z M K N i j :=
  fun x y r => (h x y r).mono le extra

namespace Sim

theorem mono (h : Sim s R a c D L) (scale : D ≤ N) (extra : L ≤ M) :
    Sim s R a c N M := by
  intro p z i j src dst H K B pos ok tail
  exact (h src dst pos (scale.trans ok) tail).mono le_rfl (Nat.add_le_add_left extra _)

theorem seq (left : Sim s R a c D L) (right : Sim s R b d D M) :
    Sim s R (.seq a b) (.seq c d) D (L+M) := by
  intro p z i j src dst H K B pos ok tail
  rw [Block.size,Block.size,← Nat.add_assoc,← Nat.add_assoc] at tail
  exact (left src.left dst.left pos ok (right src.right dst.right pos ok tail)).mono
    le_rfl (by omega)

theorem draw {k : Fin r} {l : Fin q}
    (set : ∀ x y, R x y → ∀ n : ℕ, R (x.set k (.inl n)) (y.set l (.inl n))) :
    Sim s R (.draw k) (.draw l) D 0 := by
  intro p z i j src dst H K B pos _ tail x y rel t ht u hu
  by_cases short : t < s.cost+1
  · rw [p.short_draw src.request short]; apply Trial.le_one
  have eq : K*t = K*(t-(s.cost+1))+K*(s.cost+1) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have large := Nat.le_mul_of_pos_left (s.cost+1) pos
  rw [p.draw src.request (by omega),z.draw dst.request (by omega)]
  exact Random.mean_mono fun n => tail _ _ (set x y rel n.val) _ (by omega) _ (by omega)

end Sim
end RAMLib.Online.Flat
