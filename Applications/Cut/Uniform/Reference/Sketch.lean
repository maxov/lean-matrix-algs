import Applications.Cut.Uniform.Reference.SweepChoice
import Applications.Cut.Uniform.Reference.Position
import Applications.Cut.Uniform.Solver.Walk.Sketch

/-! A missed power test leaves the old mask and all probes available.
Process the Cauchy rows using the fixed system and return the exact
median vector needed by the next weight update. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms SparseTests RAMLib RAMLib.Registers RAMLib.Online.Flat
variable {n m k q w p : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b} {u : Turn n m}
local notation "P" => Work.precision n Work.onlineExponent 5
local notation "L" => 72*(P)
local notation "D" => diagonalAt n m k p
local notation "S" => sampleBase n m k p
local notation "A" => rateBase n m k p
local notation "U" => p+n+COO.width m

theorem sketch_room (hn : 2 ≤ n) (density : m ≤ n^2) :
    m*(L)+m+4*(L)+1 < 2^ticketWidth n := by
  let j := Work.depth n + Work.probeDepth n Work.onlineExponent 5
  have h := Work.bits_two hn
  have le := Work.probe_room n Work.onlineExponent 5
  have lim := Work.sweep_room density
  have fit : m*(L) ≤ 2^j := by
    unfold j
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) le
  have lo : 2^Work.depth n ≤ 2^j := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have hi : 2^Work.probeDepth n Work.onlineExponent 5 ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have room : 2^(j+3) ≤ 2^ticketWidth n := Nat.pow_le_pow_right (by decide)
    (by unfold j Work.depth Work.probeDepth Work.onlineExponent ticketWidth; omega)
  rw [pow_add] at room
  omega

def estimateAt (n m k p : ℕ) :=
  sampleBase n m k p+24+m*(72*Work.precision n Work.onlineExponent 5)

def sketch (n m k p : ℕ) : CPU 25 :=
  let t := tickets n
  let q := poolAt n m k p
  Walk.sketch 1 (COO.columns m) (walkAt n m k p) q (diagonalAt n m k p) (rateBase n m k p)
    (Walk.probesAt q n m t) (sampleBase n m k p) n m t (Work.precision n Work.onlineExponent 5)

theorem Powered.sketch (h : Powered p w y b σ u) (miss : y.2.regs 24 ≠ .inl 0) :
    let s := σ.val
    ∃ t, Cslib.GenericRAM.ExecWithin w (Board.sketch n m k p) y.2 t
        (Walk.sketchTime n m (tickets n) (P)) ∧
      Position p w t b s ∧ t.regs 8 = y.2.regs 8 ∧
      ∃ med, Holds (view (localReg 1) t) (estimateAt n m k p) med ∧
        b.after σ u = revise b s s.labels.tail med := by
  classical
  intro s
  let W := b.walk σ u.1.1
  let f := resolve W (P) (ticketWidth n) u.1.2
  let med := Walk.estimates W (PricedState.scaled b.G b.t s) f (P) u.2
  have eq : b.after σ u = revise b s s.labels.tail med := by
    rcases h.answer with ⟨_,no⟩|⟨yes,_⟩
    · have none : ¬ ∃ i, i < 6*(P) ∧ passes b W.weight (WalkCall.power f u.2.1 (i+1)) :=
        fun ⟨i,lt,hit⟩ => no i lt hit
      obtain ⟨a,ls,labels⟩ := List.exists_cons_of_ne_nil σ.property
      change s.labels = _ at labels
      change decideTurn b s W.weight (PricedState.scaled b.G b.t s) f (P) u.2 = _
      simp only [decideTurn,labels,dite_eq_right none]
      rfl
    exact (miss yes).elim
  have limit := sketch_room b.hn (show m ≤ n^2 by simpa using b.cert.length_bound)
  have room := sample_room h.fit
  have wide : 2 < 2^ticketWidth n := by
    have lo := Work.bits_two b.hn
    exact Nat.lt_of_lt_of_le (by decide : 2 < 2^2)
      (Nat.pow_le_pow_right (by decide) (by unfold ticketWidth; omega))
  obtain ⟨x,ticketsEq,fixed⟩ := h.toSampled.system h.ok h.ones
  have low : (A)+m ≤ D := by
    have safe := pool_safe n m k p
    unfold poolAt walkAt Assembly.buffer at safe
    omega
  have norm : ∀ j, Spectral.dot (List.finRange n) (u.2.2 j) (u.2.2 j) ≤ ((2:ℝ)^((P)*13))^2 :=
    h.ok.2.2.2.1.1
  obtain ⟨t,run,out,fr,save⟩ := Walk.sketch_spec (u := (S)) (z := u.2)
    fixed low h.arrays.scaled (g := Walk.probesAt (poolAt n m k p) n m (tickets n))
    (by unfold diagonalAt Walk.endAt Grid.Coordinates.count; omega) le_rfl room.le limit wide h.probes norm
  rw [ticketsEq] at out
  have old := h.held
  obtain ⟨gap,base⟩ := old.regions
  refine ⟨t,run,old.replace (save 17 (by simp [RateLoop.persistent]))
    (save 18 (by simp [RateLoop.persistent])) ?_ ?_ ?_,save 8 (by simp [RateLoop.persistent]),
    med,out,eq⟩
  · exact fun j hj => fr j (by omega)
  · exact fun i => (fr (Owners.limit n m k+i.val) (by omega)).trans (old.incumbent i)
  intro i
  have hi : i.val < m+q := i.isLt
  exact (fr ((U)+m+i.val) (by omega)).trans (old.weights i)

end UniformCut.RAM.Numerical.Board
