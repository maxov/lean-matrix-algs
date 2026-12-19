import RealRAM.FlatExpr

namespace RealRAM.Flat
noncomputable section
variable {w : ℕ}

def arms (x y : Text) : Text :=
  .cond false (x.length+1) :: (x ++ (.jump y.length :: y))

theorem choose (m : Store w) (r : Reg) (clear : r.flag = false)
    (b : Bool) (x y : Text) (u : State w) (k : ℕ)
    (h : Fragment (if b then x else y) (m,r) u k) :
    Fragment (arms x y) (m,{r with flag := b}) u (1+k+1) := by
  intro p i hp hi atPC
  have le := atPC.bound hi
  simp only [arms,List.length_cons,List.length_append] at le ⊢
  have fld : {r with flag := false} = r := by simp [← clear]
  cases b
  · have jump : Within p i (m,{r with flag := false}) (i+1+x.length+1) (m,r) 1 :=
      single hp atPC.head (by omega) (by simp [transition,fld,add_assoc])
    have tail := h p (i+1+x.length+1) hp (by omega) atPC.tail.right.tail
    have path := jump.trans tail
    convert path.mono (Nat.le_succ _) using 1; simp; omega
  · have enter : Within p i (m,{r with flag := true}) (i+1) (m,r) 1 :=
      single hp atPC.head (by omega) (by simp [transition,fld])
    have body := h p (i+1) hp (by omega) atPC.tail.left
    have exit : Within p (i+1+x.length) u (i+1+x.length+1+y.length) u 1 :=
      single hp atPC.tail.right.head (by omega) rfl
    convert (enter.trans body).trans exit using 1; omega

def cycle (c : Bool) (x : Text) : Text :=
  .exhausted (x.length+2) :: (x ++ [.op (.advance c),.back (x.length+2),.op (.leave c)])

def spin (c : Bool) (r : Reg) (j n : ℕ) : Reg :=
  {r with idx := if c then j::r.idx else r.idx,fuel := n::r.fuel}

def guardBody (g x : Text) := g ++ (.cond true (x.length+2) :: x)

variable {p x : Text} {i j k n : ℕ} {c : Bool} {m u : Store w} {r : Reg}

theorem spin_enter (c : Bool) (m : Store w) (r : Reg) (n : ℕ) :
    Fragment [.op (.enter c)] (m,N r n) (m,spin c r 0 n) 1 := by
  apply primitive; rfl

theorem exitAt (hp : p.length < 2^w) (hi : i ≤ p.length)
    (h : At p i (cycle c x)) (m : Store w) (r : Reg) (j n : ℕ) :
    Within p (i+1+x.length+2) (m,spin c r j n) (i+(cycle c x).length) (m,r) 1 := by
  have le := h.bound hi
  have pc : p[i+1+x.length+2]? = some (.op (.leave c)) := h.tail.right.tail.tail.head
  apply single hp pc le
  cases c <;> simp [transition,perform,spin,cycle] <;> omega

theorem exhausted (hp : p.length < 2^w) (hi : i ≤ p.length)
    (h : At p i (cycle c x)) (m : Store w) (r : Reg) (j : ℕ) :
    Within p i (m,spin c r j 0) (i+(cycle c x).length) (m,r) 2 := by
  have le := h.bound hi
  simp [cycle] at le
  have jump : Within p i (m,spin c r j 0) (i+1+x.length+2) (m,spin c r j 0) 1 :=
    single hp h.head (by omega) (by simp [transition,spin,add_assoc])
  exact jump.trans (exitAt hp hi h m r j 0)

theorem advance {r' : Reg} (hp : p.length < 2^w) (hi : i ≤ p.length)
    (h : At p i (cycle c x)) (small : c = true → j+1 < 2^w)
    (work : Fragment x (m,spin c r j (n+1)) (u,spin c r' j (n+1)) k) :
    Within p i (m,spin c r j (n+1)) i (u,spin c r' (j+1) n) (1+k+1+1) := by
  have le := h.bound hi
  simp [cycle] at le
  have start : Within p i (m,spin c r j (n+1)) (i+1) (m,spin c r j (n+1)) 1 :=
    single hp h.head (by omega) (by simp [transition,spin])
  have go := work p _ hp (by omega) h.tail.left
  have inc : Within p (i+1+x.length) (u,spin c r' j (n+1)) (i+1+x.length+1)
      (u,spin c r' (j+1) n) 1 := by
    apply single hp h.tail.right.head (by omega)
    cases c <;> simp_all only [transition,perform,spin,if_true,if_false,Bool.false_eq_true,
      Option.map_some,true_implies]
  have back : Within p (i+1+x.length+1) (u,spin c r' (j+1) n) i (u,spin c r' (j+1) n) 1 :=
    single hp h.tail.right.tail.head hi (by simp [transition,show x.length+2 ≤ i+1+x.length+1 by omega]; omega)
  exact ((start.trans go).trans inc).trans back

theorem continueBody {r' : Reg} (g x : Text) (m u : Store w) (r : Reg) (a b : ℕ)
    (clear : r.flag = false)
    (test : Fragment g (m,r) (m,{r with flag := false}) a)
    (body : Fragment x (m,r) (u,r') b) : Fragment (guardBody g x) (m,r) (u,r') (a+(1+b)) := by
  apply test.seq
  intro p i hp hi h
  have le := h.bound hi
  simp only [List.length_cons] at le ⊢
  have go : Within p i (m,{r with flag := false}) (i+1) (m,r) 1 :=
    single hp h.head (by omega) (by simp [transition,← clear])
  convert go.trans (body p _ hp (by omega) h.tail) using 1; omega

theorem earlyExit {g : Text} (hp : p.length < 2^w) (hi : i ≤ p.length)
    (h : At p i (cycle false (guardBody g x))) (clear : r.flag = false)
    (test : Fragment g (m,spin false r j (n+1))
      (m,{spin false r j (n+1) with flag := true}) k) :
    Within p i (m,spin false r j (n+1)) (i+(cycle false (guardBody g x)).length) (m,r) (1+k+1+1) := by
  have le := h.bound hi
  simp [cycle,guardBody] at le
  have start : Within p i (m,spin false r j (n+1)) (i+1) (m,spin false r j (n+1)) 1 :=
    single hp h.head (by omega) (by simp [transition,spin])
  have tst := test p (i+1) hp (by omega) h.tail.left.left
  have jump : Within p (i+1+g.length) (m,{spin false r j (n+1) with flag := true})
      (i+1+(guardBody g x).length+2) (m,spin false r j (n+1)) 1 := by
    apply single hp h.tail.left.right.head (by simp [guardBody]; omega)
    simp [transition,spin,guardBody,← clear]
    omega
  exact ((start.trans tst).trans jump).trans (exitAt hp hi h m r j (n+1))

end
end RealRAM.Flat
