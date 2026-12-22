import Algorithms.Graph.Electrical.Power.Step

namespace GraphAlgorithms.Electrical.Power
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m w p j k : ℕ} {s t : D} {G : Graph n m} {x y : Vec n}

def loop : Block := .loop (belowLength 22 23) body

theorem loop_spec (start : Live G (center x) k 0 0 s) (space : dense.extent n m < 2^w)
    (fit : k < 2^w) :
    ∃ t, ExecWithin w loop s t (count G x k * (cost n + 2) + 2) ∧
      ∃ l, Live G (iter G x (count G x k)) l (count G x k) (flag G x k) t := by
  let r := count G x k
  let b := flag G x k
  have spec := count_spec G x k
  have le : r ≤ k := spec.1
  have past : ∀ i, i+1 < r → ¬hit G x i := spec.2.1
  have result : (b = 0 ∧ r = k ∧ ∀ i < k, ¬hit G x i) ∨
      (b = 1 ∧ ∃ i, r = i+1 ∧ hit G x i) := spec.2.2
  let I (i : ℕ) (d : D) := i ≤ r ∧
    (((i < r ∨ b = 0) ∧ Live G (iter G x i) k i 0 d) ∨
     (i = r ∧ b = 1 ∧ Live G (iter G x i) 0 i 1 d))
  have guard (i d) (hd : I i d) :
      (belowLength 22 23).eval w d = some (decide (i < r)) := by
    obtain ⟨hi,⟨h,run⟩|⟨endAt,_,run⟩⟩ := hd
    · rw [wordLt_eval (by omega : i < 2^w) fit run.index run.limit]
      have iff : i < k ↔ i < r := by rcases result with h|h <;> omega
      simp [iff]
    · rw [wordLt_eval (by omega : i < 2^w) (Nat.two_pow_pos w) run.index run.limit]
      simp [endAt]
  have init : I 0 s := by
    refine ⟨Nat.zero_le _,.inl ⟨?_,start⟩⟩
    rcases result with ⟨eq,_⟩|⟨_,a,ha,_⟩ <;> omega
  have step (i d) (hd : I i d) (hi : i < r) : ∃ e, ExecWithin w body d e (cost n) ∧ I (i+1) e := by
    obtain ⟨_,⟨_,live⟩|⟨endAt,_⟩⟩ := hd
    case inr => omega
    obtain ⟨t,run,post⟩ := body_spec live space (by omega)
    rw [← iter] at post
    refine ⟨_,run,hi,?_⟩
    rcases post with ⟨yes,out⟩|⟨no,out⟩
    · have stop : i+1 = r := by
        by_contra bad
        exact past i (by omega) yes
      rcases result with ⟨_,_,miss⟩|⟨hit,_⟩
      · exact False.elim (miss i (by omega) yes)
      exact .inr ⟨stop,hit,out⟩
    · refine .inl ⟨?_,out⟩
      rcases result with ⟨eq,_⟩|⟨_,a,ha,good⟩
      · exact .inr eq
      have ne : i ≠ a := by rintro rfl; exact no good
      omega
  obtain ⟨j,t,run,h,exit⟩ := Cslib.Program.ExecWithin.loop_invariant_state
    (I := instructionSet (M := real) w 24) (t := belowLength 22 23) (body := body)
    (T := cost n) I (fun i => r-i) (by
      intro i d hd test
      change (belowLength 22 23).eval w d = some true at test
      have hi : i < r := by simpa [guard i d hd] using test
      obtain ⟨e,run,next⟩ := step i d hd hi
      exact ⟨_,_,run,next,by omega⟩) init (by
      intro i d hd test
      change ¬(belowLength 22 23).eval w d = some true at test
      change (belowLength 22 23).eval w d = some false
      simpa [guard i d hd] using test)
  change (belowLength 22 23).eval w t = some false at exit
  have endAt : r ≤ j := by simpa [guard j t h] using exit
  have eq := h.1.antisymm endAt
  subst j
  refine ⟨_,run,?_⟩
  change ∃ l, Live G (iter G x r) l r b t
  rcases h.2 with ⟨lt|zero,done⟩|⟨_,one,done⟩
  · omega
  · exact ⟨_,zero.symm ▸ done⟩
  · exact ⟨_,one.symm ▸ done⟩

end
end GraphAlgorithms.Electrical.Power
