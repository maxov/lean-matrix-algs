import Algorithms.Cut.Uniform.Solver.Reload
import Algorithms.Machine.Randomness.Online.Tape

/-! Execute all occupation solves in one live region. The entire
rate tape is available to the continuation in the probability proof.
Only the final occupation needs to remain in the machine. -/
noncomputable section
namespace UniformCut.RAM.RateLoop
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open Conditioning RAMLib RAMLib.Online RAMLib.Online.Flat
variable {n m k p j w h v pc H T u g : ℕ} {G : GraphAlgorithms.Graph n m} {α : Vec n}
    {s : Data 25} {prog : Program 25} {score : Score (Exit 25)} {wide : 2^1 < 2^v}
local notation "prec" => solverBits p j

def iteration (h u g n m k bits i : ℕ) : Flat.Block 25 :=
  .seq (.cpu (args h u g n m k bits i)) (advance h n m k bits)

def iterations (h u g n m k bits : ℕ) :=
  Flat.Block.sequence (iteration h u g n m k bits) 0 (rounds n)

def per (src : Online.Source) (n m k bits : ℕ) :=
  (21*m+34*n+77)+advanceTime src n m k bits

structure Stage (G : GraphAlgorithms.Graph n m) (α : Vec n) (h w k bits : ℕ)
    (s : Data 25) (i : ℕ) (state : ℕ × Vec n) (y : Data 25) : Prop where
  index : state.1 = i
  keep : Saved h n w s y
  ready : if i = 0 then input G α h k bits i state.2 y else
    ∀ j, y.mem (h+j.val) = .inr (state.2 j)

structure Finished (h w : ℕ) (s z : Data 25) (d : Vec n) : Prop extends Saved h n w s z where
  vector : ∀ i, z.mem (h+i.val) = .inr (d i)

theorem iterations_spec (edges : ∀ e, G.src e ≠ G.dst e)
    (place : Placed (Source.coin v wide) prog pc (iterations h u g n m k (prec)))
    (base : Base G α u g h s) (start : input G α h k (prec) 0 1 s)
    (hn : 0 < n) (hw : Machine.Stream.Wide n m (logCopies n k) (prec) k w)
    (room : Assembly.next n h+2^w ≤ 2^v) (timed : score.deadline = true)
    (f : Tape n m k → ℝ)
    (miss : ∀ t, ¬ Sound G α p j w t → 1 ≤ f t)
    (done : ∀ t z, Sound G α p j w t →
      Finished h w s z (occupation G α p j w t (rounds n)) →
      Bound (Flat.step (Source.coin v wide) prog) score
        (pc+(iterations h u g n m k (prec)).size,z) H T (f t)) :
    Bound (Flat.step (Source.coin v wide) prog) score (pc,s) H
      (rounds n*per (Source.coin v wide) n m k (prec)+T)
      ((distribution G edges α j w .binary p k).mean f) := by
  have fit : Machine.Stream.frontSize n m < 2^w := Machine.Stream.front_fits
    (Machine.systemInput G 1 α (prec)) hn hw
  let I := Stage G α h w k (prec) s
  refine Bound.tape (iteration h u g n m k (prec))
    (fun state => Adaptive.law .binary k (query G edges state.2))
    (step G α p j w) (Accepts G α p j w) I place
    ⟨rfl,Saved.refl ..,by simpa using start⟩ ?_ f
    (fun t bad => miss t (fun ok => bad ok.2)) ?_
  · rintro i ⟨r,d⟩ y offset part ⟨eq,old,ready⟩ U loss bad cont
    change r = i at eq
    subst r
    obtain ⟨z,go,saved,loaded⟩ := reload (d := d) (j := i) base old hw room fit ready
    have run := advance_spec (H := H) (T := U) edges part.right loaded hn hw room timed loss bad
      (by
        intro ticket a ok out
        have next : I (i+1) (step G α p j w (i,d) ticket) a :=
          ⟨rfl,saved.update out,by rw [ite_eq_right (by omega)]; exact out.vector⟩
        simpa only [iteration,Flat.Block.size,Nat.add_assoc] using cont ticket a ok next)
    have cpu := Bound.cpu part.left go run
    rw [show score.pay (21*m+34*n+77) 0 = 0 by simp [Score.pay,(score.limited timed).1],
      zero_add] at cpu
    exact cpu.mono le_rfl (by unfold per; omega) le_rfl
  · intro t z _ last
    by_cases ok : Sound G α p j w t
    · have eq := SC.play_along (step := step G α p j w) (t := t)
        (s := (0,1)) (fun r => (r,occupation G α p j w t r)) rfl
        (fun r hr => by simp only [occupation,dite_eq_left hr]; rfl)
      rw [eq,zero_add] at last
      have nonzero : rounds n ≠ 0 := by unfold rounds RealCut.iters; omega
      have vec := last.ready
      rw [ite_eq_right nonzero] at vec
      exact done t z ok ⟨last.keep,vec⟩
    · exact (Bound.late timed).mono le_rfl le_rfl (miss t ok)

end UniformCut.RAM.RateLoop
