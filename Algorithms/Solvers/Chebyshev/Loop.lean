import Algorithms.Solvers.Chebyshev.Step
import Computation.Memory.Peak

/-! Run the requested number of passes. Charge scans of the current
iterate and of the residual at their actual query prices. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G)
  {w i : ℕ} {s : Machine}

def loop : Program := .loop (belowLength 17 16) (body A B)
def program : Program := .seq setup (loop A B)

def fees := ∑ i ∈ Finset.range z.k, (cost A B z i + 32*z.n+42+2)
def budget := 4*z.n+34+(fees A B z+2)+1
def answer := List.ofFn (iterate A B z z.k)

private theorem guard_eval (hi : i ≤ z.k) (h : LiveState A B z i w s) :
    (belowLength (K := ℝ) 17 16).eval w s = some (decide (i < z.k)) :=
  belowLength_eval h.fixed.fits hi h.fixed.idx h.fixed.count

theorem loop_spec (h : LiveState A B z 0 w s) :
    ∃ t, ExecWithin w (loop A B) s t (fees A B z+2) ∧
      LiveState A B z z.k w t ∧ Changes A B z s t := by
  exact Realizes.foldRange (c := belowLength 17 16) (body := body A B) (m := z.k)
    (fun i w (_ : Unit) => LiveState A B z i w) (fun _ _ => ())
    (fun i _ => cost A B z i + 32*z.n+42)
    (fun _ _ _ _ le hs => guard_eval A B z le hs)
    (fun _ lt _ _ _ hs => body_spec A B z lt hs)
    (F := Changes A B z) Frame.refl (fun _ _ _ f g => f.trans g) w () s h

theorem envelope {T : ℕ} (bound : ∀ i < z.k, cost A B z i ≤ T) :
    budget A B z ≤ 4*z.n+37+z.k*(T+32*z.n+44) := by
  have total : fees A B z ≤ z.k*(T+32*z.n+44) := by
    conv_rhs => rw [← Finset.card_range z.k,← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i hi
    have := bound i (Finset.mem_range.mp hi)
    omega
  unfold budget
  omega

/-- Operator data stay in place. Across each loop boundary only four
vectors can change. A partial pass is charged at its full time bound. -/
def peak (n T : ℕ) := 4*n+34 + (4*n + (T+32*n+42+2))

theorem loop_peak {t : Machine} {T j : ℕ} (h : LiveState A B z 0 w s)
    (bound : ∀ i < z.k, cost A B z i ≤ T) (run : Exec w (loop A B) s t j) :
    Clock.Local w (loop A B) s j (4*z.n + (T+32*z.n+42+2)) := by
  let W := Finset.Ico 1 (1+z.n) ∪ Finset.Ico (extent A B z) (limit A B z)
  let I (i : ℕ) := LiveState A B z i w
  have size : W.card ≤ 4*z.n := by
    apply (Finset.card_union_le ..).trans
    simp [limit]; omega
  have done (y : Machine) (hy : I z.k y) :
      (belowLength (K := ℝ) 17 16).eval w y = some false :=
    (guard_eval A B z le_rfl hy).trans (by simp)
  have next (i : ℕ) (hi : i < z.k) (y : Machine) (hy : I i y) :
      (belowLength (K := ℝ) 17 16).eval w y = some true ∧
        ∃ a n, n ≤ T+32*z.n+42 ∧ Exec w (body A B) y a n ∧
          I (i+1) a ∧ Frame Set.univ (↑W) y a := by
    obtain ⟨a,⟨n,le,ex⟩,post,fr⟩ := body_spec A B z hi hy
    have := bound i hi
    exact ⟨(guard_eval A B z hi.le hy).trans (by simp [hi]),
      a,n,by omega,ex,post,by simpa [W,Changes,writable] using fr⟩
  obtain ⟨_,_,proof,_,storage⟩ := Clock.loop W I h done next
  rw [(proof.unique run).2] at storage
  intro pre post i le y runs
  obtain ⟨U,card,f⟩ := storage pre post i le y runs
  exact ⟨U,by omega,f⟩

end MatrixAlgorithms.Chebyshev.RAM
