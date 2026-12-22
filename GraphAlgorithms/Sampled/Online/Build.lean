import GraphAlgorithms.Sampled.Online.Eliminate
import GraphAlgorithms.Sampled.Radix.Build

/-! Compose initialization, exact randomized elimination and sparse
output packing. Both output and work are indexed by the ideal law. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Refinement (Problem cache)
open Radix (layout)
noncomputable section

variable {r pc H B u c : ℕ} {s : D} {a : Problem} {src : Online.Source}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def builder : Flat.Block 24 :=
  .seq (.cpu Radix.initializeRows) (.seq loop (.cpu Radix.pack))

def fixed (s : Online.Source) (n m r : ℕ) :=
  initTime n m r + 11 + 38*((m+n)*r) + n*(Tally.unitTime s+94) + 2 + 7*n + 57

def work (s : Online.Source) (n m r : ℕ) (z : Discrete.Result (n+1)) :=
  fixed s n m r + (216+2*Tally.unitTime s)*z.1.draws + 7*z.2

def law (a : Problem) (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r) :=
  Discrete.ideal leftEndpoints Fin.succ (Nat.le_succ a.n)
    (Elim.setupNonneg a.G a.x nn r hr) (split_size (Schur.grounded a.G a.x nn) r hr)

structure Built (a : Problem) (r w : ℕ) (z : Store (a.n+1)) (F : Raw a.n a.n) (t : D) : Prop where
  represents : Represents z F
  path : ∀ (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r), Path (active a.n) (Elim.setupNonneg a.G a.x nn r hr) z
  output : slice 7 resultEnc w ⟨a.n,F⟩ t
  input : OutputsSlice t.mem 0 (Refinement.enc.encode a)
  packed : OutputsSlice t.mem (cache a) (Refinement.packed a F)
  zero : t.regs 0 = .inl 0
  bound : F.ops.length ≤ (a.n+1)*((a.m+a.n)*r)

theorem builder_spec (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (radix : ReadyRadix src (layout a r) s)
    (hw : Cslib.WordRAM.logWidth 8 (volume a.n a.m r) ≤ src.width)
    (space : Space src (a.n+1) ((a.m+a.n)*r) δ)
    (place : Flat.Placed src program pc builder)
    (f : Discrete.Result (a.n+1) → ℝ)
    (done : ∀ z F t, Built a r src.width z.1 F t →
      Tally (Flat.step src program) score (pc+builder.size,t) H B δ
        (u+work src a.n a.m r z) (c+a.n+2*z.1.draws) (f z)) :
    Tally (Flat.step src program) score (pc,s) H B δ u c (law a nn hr f) := by
  let x := layout a r
  let A := Schur.grounded a.G a.x nn
  let L := Elim.split A r hr
  have cap : L.length ≤ (a.m+a.n)*r := split_size A r hr
  obtain ⟨wide,old,fit,_⟩ := Radix.space a r hw
  have eq := x.layout
  have same : (layout a r).pool = x.pool := rfl
  obtain ⟨y,init,h,mem⟩ := Radix.initialize_with (a := a) (source := ReadyRadix src x)
    nn hr zero data count (fun t keep => (keep (x.pool-1) (by omega)).trans radix) wide old fit
  apply Tally.cpu place.left init
  apply loop_spec leftEndpoints h space (le_refl _) cap fit place.right.left f
  intro z d b endState path _ pay
  obtain ⟨t,F,pack,rep,stored,ret,zero',rest⟩ := Radix.pack_spec (a := a) (r := r)
    endState.header endState.packed endState.cap fit
  have off : x.tickets = Radix.place a r+1+1 := rfl
  change x.high < 2^src.width at fit
  unfold Radix.place at off
  have len := rep.length.trans endState.cap
  have result : Built a r src.width z.1 F t := by
    refine ⟨rep,fun _ _ => path,result_slice ret stored (by omega),keepSlice data ?_,stored,zero',len⟩
    intro i hi
    rw [Refinement.size] at hi
    rw [zero_add]
    exact (rest i (by omega)).trans ((endState.mem i (by omega)).trans (mem i (by omega)))
  apply Tally.cpu place.right.right pack
  have post := done z F t result
  rw [show pc+builder.size = pc+Radix.initializeRows.size+loop.size+Radix.pack.size by
    simp [builder,Flat.Block.size,add_assoc]] at post
  have p : potential L (Elim.active a.n) ≤ 2*L.length := handshake L _
  change b+credit src (Elim.initial L) ≤
    19*potential L (Elim.active a.n)+loopTime src a.n z.1 z.2 at pay
  change Tally _ _ _ _ _ _ _ (c+a.n+2*(z.1.draws-0)) _
  rw [Nat.sub_zero]
  exact post.mono (by
    simp only [work,fixed,loopTime,credit,Elim.initial,Nat.add_mul] at pay cap ⊢
    omega) le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
