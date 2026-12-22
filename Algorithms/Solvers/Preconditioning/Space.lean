import Algorithms.Solvers.Preconditioning.Prepared
import Algorithms.Machine.Memory.Peak

/-! Storage for a preconditioned iteration is independent of the
number of iterations. At most three vectors change across a back edge. -/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator
noncomputable section

variable {F G : Shape} {A : Family F} {B : Family G} {z : Input F G}
    {w p q r u m j : ℕ} {s t : D}

theorem loop_peak (h : live A B z (trailing z.n p q r u) 0 w z.x s)
    (bound : ∀ i < z.k, work A B z (iterate A B z i)+1 ≤ m)
    (run : Exec w (loop A B 21 22) s t j) :
    Clock.Local w (loop A B 21 22) s j (3*z.n+(m+2)) := by
  let buf := trailing z.n p q r u
  let I (i : ℕ) := invariant A B z buf s i w (iterate A B z i)
  let W := Finset.Ico (u+1) (u+1+3*z.n)
  have size : W.card = 3*z.n := by simp [W]
  have start : I 0 s := ⟨h,rfl,fun _ => s,rfl,rfl,by simp⟩
  have stop (y) (hy : I z.k y) :
      (belowLength (K := ℝ) 17 16).eval w y = some false :=
    (belowLength_eval hy.1.1.fits le_rfl hy.1.1.idx hy.1.1.count).trans (by simp)
  have next (i : ℕ) (hi : i < z.k) (y : D) (hy : I i y) :
      (belowLength (K := ℝ) 17 16).eval w y = some true ∧
        ∃ a n, n ≤ m ∧ Exec w (body A B 21 22) y a n ∧ I (i+1) a ∧ Frame Set.univ (↑W) y a := by
    obtain ⟨a,⟨n,le,ex⟩,post,fr⟩ := body_spec A B z buf s i hi w _ _ hy
    refine ⟨(belowLength_eval hy.1.1.fits hi.le hy.1.1.idx hy.1.1.count).trans (by simp [hi]),
      a,n,le.trans (bound i hi),ex,?_,fr.mono le_rfl ?_⟩
    · rw [post.2.1] at post
      exact post
    intro l hl
    simp [writable,buf,trailing] at hl
    simp [W]
    omega
  obtain ⟨_,_,proof,_,peak⟩ := Clock.loop W I start stop next
  rw [size,(proof.unique run).2] at peak
  exact peak

theorem fromZero_peak (h : Prepared A B z w p q r u s) (unit : z.rate = 1) (zero : z.x = 0)
    (bound : ∀ i < z.k, work A B z (iterate A B z i)+1 ≤ m)
    (run : Exec w (fromZero A B) s t j) :
    Clock.Local w (fromZero A B) s j (4*z.n+12+(3*z.n+(m+2)+1)) := by
  obtain ⟨d,start,ok,_⟩ := startZero_spec h unit
  rw [← zero] at ok
  obtain ⟨y,⟨l,_,body⟩,⟨last,_⟩,_⟩ := loop_spec A B z _ ok
  have fit := h.room
  have ret := exec_wordSub (a := 21) (dst := 17) (i := u+1) last.cur last.one
    (by omega : u+1 < 2^w) (by omega)
  have peak := loop_peak ok bound body
  rw [← ((start.seq (body.seq ret)).unique run).2]
  exact Clock.Local.seq start (peak.append _ 1)

end
end MatrixAlgorithms.Preconditioned
