import RealRAM.TournamentRAM
import RealRAM.Countdown

namespace RealRAM.Tournament
noncomputable section

variable {n i j k : ℕ} {s t : Memory} {x : Keys} {a r tr : Table}

theorem Prefix.play (h : Prefix n x a r tr k) (hi : i < n) :
    Prefix n x a r (Tournament.play n x tr i) k := by
  have eq (j : ℕ) : Tournament.play n x tr i (n+j) = tr (n+j) :=
    Function.update_of_ne (by omega : n+j ≠ i) _ _
  refine ⟨h.bound,h.inverse,h.sorted,?_,?_⟩
  · intro l hl j hj live
    rw [eq] at live
    exact h.before _ hl _ hj live
  intro j hj
  rw [eq]
  exact h.leaves _ hj

def depth (i : ℕ) := if i = 0 then 0 else Nat.log 2 i + 1

theorem depth_step (hi : i ≠ 0) : depth i = depth (i/2)+1 := by
  by_cases one : i = 1
  · subst i; simp [depth]
  have h := Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ i)
  rw [depth, ite_eq_right hi, depth, ite_eq_right (by omega : i/2 ≠ 0), h]

theorem depth_le (i : ℕ) : depth i ≤ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases zero : i = 0
    · simp [depth,zero]
    rw [depth_step zero]
    have := ih (i/2) (by omega)
    omega

def cursor : NatExpr 1 true := NatExpr.load 6 (.lit 0)
def moveUp := matchAt cursor ;; .storeNat 6 (.lit 0) (.quot cursor (.lit 2))
def stop := Test.lt cursor (.lit 1)
def repair := Code.guardedLoop (header 0) stop moveUp

structure Partial (s : Memory) (n k i : ℕ) (t : Memory) : Prop where
  frame : Preserved s t
  emitted : Prefix n (s.scalar 1) (t.nat 3) (t.nat 4) (t.nat 5) k
  tree : Ready n (s.scalar 1) (t.nat 5) i
  pos : t.nat 6 0 = i
  bound : i < n

theorem up_spec (e : Env 1) (hn : s.nat 0 0 = n) :
    Hoare moveUp (Partial s n k i) (Partial s n k (i/2)) (80 + 6) e := by
  apply liftHoare
  intro t h
  apply (match_spec e t cursor i (h.frame.size hn) (h.frame.key rfl) h.pos (by decide)).bind
  rintro u hu v hv
  subst v
  subst u
  let w := t.writeNat 5 i (best n (s.scalar 1) (t.nat 5) i)
  have ptr : w.nat 6 0 = i := by simp [w, Memory.writeNat,h.pos]
  refine ⟨?_,le_rfl⟩
  change Partial s n k (i/2) (w.writeNat 6 0 (w.nat 6 0 / 2))
  rw [ptr]
  refine ⟨(h.frame.write (by decide) _ _).write (by decide) _ _, ?_, ?_, ?_, ?_⟩
  · simpa [w, Memory.writeNat, play] using h.emitted.play h.bound
  · simpa [w, Memory.writeNat, play] using ready_play h.tree
  · simp [Memory.writeNat]
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) h.bound

def SortedPrefix (s : Memory) (n k : ℕ) (t : Memory) :=
  Preserved s t ∧ Prefix n (s.scalar 1) (t.nat 3) (t.nat 4) (t.nat 5) k ∧
    Ready n (s.scalar 1) (t.nat 5) 0

theorem repair_spec (e : Env 1) (hn : s.nat 0 0 = n) :
    Hoare repair (fun t => ∃ i, Partial s n k i t) (SortedPrefix s n k)
      (8 + (Nat.log 2 n + 1) * 93) e := by
  apply liftHoare
  rintro t ⟨i,h⟩
  let I := fun d u => ∃ j, Partial s n k j u ∧ depth j = d
  have stop_eq (d : ℕ) (u : Memory) (hu : I d u) : stop.read e u = true ↔ d = 0 := by
    obtain ⟨j,p,rfl⟩ := hu
    change decide (u.nat 6 0 < 1) = true ↔ _
    simp [p.pos,depth]
  have step (j : ℕ) : Hoare moveUp (I (j+1)) (I j) 86 e := by
    rintro u ⟨l,p,eq⟩
    have nz : l ≠ 0 := by rintro rfl; simp [depth] at eq
    rw [depth_step nz] at eq
    obtain ⟨pp,time⟩ := up_spec e hn u p
    exact ⟨⟨_,pp,Nat.succ.inj eq⟩,time⟩
  have bound : depth i ≤ (header 0).read e t := by
    change depth i ≤ t.nat 0 0
    rw [h.frame.size hn]
    exact (depth_le i).trans h.bound.le
  apply (Hoare.countdown (header 0) stop (depth i) 86 I (P := (· = t))
    (by rintro u hu; subst u; exact ⟨bound,i,h,rfl⟩) stop_eq step).weaken (fun _ => id)
  · rintro u ⟨j,p,d⟩
    have : j = 0 := by simpa [depth] using d
    subst j
    exact ⟨p.frame,p.emitted,p.tree⟩
  · change 3 + (5 + depth i * 93) ≤ _
    have := Nat.log_mono_right (b := 2) h.bound.le
    unfold depth
    split <;> omega

end
end RealRAM.Tournament
