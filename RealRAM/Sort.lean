import RealRAM.TournamentRepair

namespace RealRAM.Tournament
noncomputable section
variable {n k : ℕ} {s : Mem}

def champion := Addr.load 5 (.lit 1)
def leaf := Addr.add (header 0) champion

/-- Emit the winner and its inverse rank before invalidating its leaf. -/
def extract : Cmd :=
  .storeNat 3 idx champion ;;
  .storeNat 4 champion idx ;;
  .storeNat 6 (.lit 0) (.quot leaf (.lit 2)) ;;
  .storeNat 5 leaf (header 0)

theorem extract_spec (hn : s.nat 0 0 = n) (hk : k < n) :
    Triple extract (SortedPrefix s n k)
      (fun u => ∃ i, Partial s n (k+1) i u) 25 [k] := by
  rintro t ⟨p,h,ok⟩
  let w := t.nat 5 1
  have hw : w < n := (h.winner ok hk).1
  have nt := p.size hn
  let u := (((t.writeNat 3 k w).writeNat 4 w k).writeNat 6 0 ((n+w)/2)).writeNat 5 (n+w) n
  have run : (extract.run [k] t).1 = u := by
    simp [extract, Cmd.run, champion, leaf, header, idx, Addr.eval, Mem.writeNat, u, w, nt]
  refine ⟨?_,le_rfl⟩
  rw [run]
  refine ⟨(n+w)/2, ?_, ?_, ?_, ?_, by omega⟩
  · exact (((p.write (by decide) _ _).write (by decide) _ _).write
      (by decide) _ _).write (by decide) _ _
  · simpa [u,w,Mem.writeNat] using h.extend ok hk
  · simpa [u,w,Mem.writeNat] using replace_leaf ok (Nat.le_add_right n w)
  · simp [u,Mem.writeNat]

def popTime (n : ℕ) := 25 + (8 + (Nat.log 2 n + 1) * 93)
def sortTime (n : ℕ) := (3 + n*8) + ((5 + (n-1)*82) + (3 + n * (popTime n + 2)))

def sort := init ;; buildTree ;; .loop (header 0) (extract ;; repair)

theorem prefix_spec (s : Mem) (hn : s.nat 0 0 = n) :
    Triple sort (· = s) (SortedPrefix s n n) (sortTime n) := by
  apply (init_spec s hn).seq
  apply (build_spec s hn).seq
  apply Triple.loop_const (header 0) n (SortedPrefix s n) (popTime n)
  · rintro t ⟨p,leaves,done⟩
    refine ⟨p.size hn, p, ?_, fun j hj lt _ => done j (by omega) lt⟩
    constructor
    · simp
    · simp
    · simp
    · simp
    · exact fun j hj => Or.inl ⟨leaves j hj, by simp⟩
  intro k hk
  exact (extract_spec hn hk).seq (repair_spec [k] hn)

def Output (x : Vec n) (s : Mem) (t : Mem) : Prop :=
  Preserved s t ∧ ∃ π : Equiv.Perm (Fin n), Monotone (x ∘ π) ∧
    (∀ i : Fin n, t.nat 3 i = (π i).val) ∧ (∀ i : Fin n, t.nat 4 i = (π.symm i).val)

theorem sort_spec (s : Mem) (x : Vec n) (hn : s.nat 0 0 = n) (hx : Holds 1 x s) :
    Triple sort (· = s) (Output x s) (sortTime n) := by
  apply (prefix_spec s hn).post
  rintro t ⟨p,h,_⟩
  obtain ⟨π,mono,rank,inv⟩ := h.permutation
  refine ⟨p,π,?_,rank,inv⟩
  intro i j hij
  rw [Function.comp_apply, Function.comp_apply, ← hx (π i), ← hx (π j)]
  exact mono hij

theorem sort_bound (n : ℕ) :
    sortTime n ≤ 11 + 218*n + 93*(n * Nat.log 2 n) := by
  unfold sortTime popTime
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, ← Nat.mul_assoc]
  rw [Nat.mul_assoc 93 n _]
  omega

end
end RealRAM.Tournament
