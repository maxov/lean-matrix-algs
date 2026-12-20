import GraphAlgorithms.Banked.SchurBuild
import GraphAlgorithms.Banked.SchurGround
import UniformCut.SparseSolve

/-! End-to-end exact graph elimination. Setup assembles the graph, pays for
dense Schur updates, and records a sparse list of edits. A new RHS only
needs two copies, the stored diagonal, and two passes over that list. -/
namespace UniformCut.RAM.Exact
noncomputable section
open RealRAM MatrixAlgorithms.SparseFactor RealRAM.Schur RealRAM.Schur.RAM Matrix
variable {n m p : ℕ} (G : RealRAM.Graph n m) (d b : Vec n)

def setup := Electrical.Assembly.build ;; shiftDiagonal ;; Schur.RAM.compile
def setupCost (n m : ℕ) := 33 + 73*n + 72*n^2 + 84*n^3 + 96*m

theorem setup_spec (hd : ∀ i, 0 ≤ d i) :
    Hoare setup (fun s => Input G d b s ∧ s.nat 0 2 = p)
      (Ready G d b p (packed (system_network G d hd))) (setupCost n m) := by
  rw [show setupCost n m = Electrical.Assembly.cost n m +
    ((3+n*21) + (12 + 52*n + 46*n^2 + 84*n^3)) by
      unfold setupCost Electrical.Assembly.cost
      ring]
  apply liftHoare
  rintro s ⟨h,hp⟩
  apply (Electrical.Assembly.build_spec G h.graph).bind
  rintro t ⟨f,mat⟩
  have ht := h.keep f (by decide)
  apply (shiftDiagonal_spec G ht.graph.vertices ht.diag mat).seq
  apply (compile_spec (system_network G d hd)).weaken _ (fun _ => id) le_rfl
  rintro u ⟨g,shifted⟩
  exact ⟨ht.keep g (by decide), by rw [g.nat,f.nat,hp], shifted⟩

/-- The exact builder meets the same interface as a future randomized one. -/
theorem builder (pos : ∀ i, 0 < d i) :
    Hoare setup (fun s => Input G d b s ∧ s.nat 0 2 = p)
      (fun t => Input G d b t ∧ t.nat 0 2 = p ∧
        ∃ F, Stored F t ∧ Good F (system G d) ∧ F.ops.length ≤ n*n) (setupCost n m) := by
  apply (setup_spec G d b (fun i => (pos i).le)).post
  rintro t ⟨h,hp,f⟩
  exact ⟨h,hp,_,f,packed_good _ (system_strict G d pos),packed_length _⟩

def query := copyVec 5 7 ;; correction ;; copyVec 7 6
def queryCost (n q : ℕ) := 15 + 22*n + 50*q

theorem query_spec (F : Factor n) :
    Hoare query (Ready G d b p F)
      (fun t => Ready G d b p F t ∧ Holds 6 (correct F b) t)
      (queryCost n F.ops.length) := by
  rw [show queryCost n F.ops.length =
    (3+n*6) + (correctionTime n F.ops.length + (3+n*6)) by
      unfold queryCost correctionTime
      ring]
  apply liftHoare
  rintro s ⟨h,hp,hF⟩
  apply (copy_spec s 5 7 b h.graph.vertices h.rhs).bind
  rintro t ⟨f,r⟩
  have ht := h.keep f (by decide)
  apply (correction_spec (hF.keep f (by decide) (by decide)) ht.graph.vertices r).bind
  rintro u ⟨g,z⟩
  have hu := ht.keep g (by decide)
  apply (copy_spec u 7 6 _ hu.graph.vertices z).post
  rintro v ⟨k,y⟩
  exact ⟨⟨hu.keep k (by decide),by rw [k.nat,g.nat,f.nat,hp],
    (hF.keep (f.trans g) (by decide) (by decide)).keep k (by decide) (by decide)⟩,y⟩

def program := setup ;; query
def cost (n m : ℕ) := 48 + 95*n + 122*n^2 + 84*n^3 + 96*m

theorem program_spec (hd : ∀ i, 0 ≤ d i) :
    let F := packed (system_network G d hd)
    Hoare program (Input G d b)
      (fun t => Input G d b t ∧ Stored F t ∧ Holds 6 (correct F b) t) (cost n m) := by
  intro F
  apply liftHoare
  intro s hs
  have run := (setup_spec (p := s.nat 0 2) G d b hd).seq (query_spec G d b F)
  apply run.weaken _ _ _
  · rintro t rfl
    exact ⟨hs,rfl⟩
  · rintro t ⟨⟨h,_,store⟩,y⟩
    exact ⟨h,store,y⟩
  have len : F.ops.length ≤ n*n := packed_length _
  unfold setupCost queryCost cost
  rw [← pow_two] at len
  omega

/-- The original, possibly disconnected or edgeless, graph Laplacian. -/
theorem lap_solve (compatible : ∃ x, G.lap *ᵥ x = b) :
    Hoare program (Input G 0 b)
      (fun t => ∃ y, Holds 6 y t ∧ G.lap *ᵥ y = b) (cost n m) := by
  have z : system G 0 = G.lap := by
    change diagonal (fun _ => 0) + G.lap = _
    rw [diagonal_zero,zero_add]
  have c : ∃ x, system G 0 *ᵥ x = b := by rw [z]; exact compatible
  apply (program_spec G 0 b (fun _ => le_rfl)).post
  rintro t ⟨_,_,y⟩
  exact ⟨_,y,by rw [← z]; exact packed_consistent _ c⟩

/-- The same algorithm handles all strictly positive shifts, without any
weighted-degree restriction or supplied preconditioner. -/
theorem solve (pos : ∀ i, 0 < d i) :
    Hoare program (Input G d b)
      (fun t => Input G d b t ∧ ∃ y, Holds 6 y t ∧ system G d *ᵥ y = b)
      (cost n m) := by
  apply (program_spec G d b (fun i => (pos i).le)).post
  rintro t ⟨h,_,y⟩
  exact ⟨h,_,y,packed_solve _ (system_strict G d pos) b⟩

theorem sdd_solve (pos : ∀ i, 0 < d i) :
    Hoare program (Input G d b) (solveOutput G d b) (cost n m) := by
  apply (solve G d b pos).post
  rintro t ⟨_,y,hy,sol⟩
  rw [system, mulVec_eq_applyM] at sol
  refine ⟨y,hy,sol,fun ε => ⟨y,sol,?_⟩,fun τ => ?_⟩
  · have nn : 0 ≤ quad (system G d) y := by
      rw [system_energy]
      exact add_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (pos i).le (sq_nonneg _)) (G.energy_nonneg y)
    rw [energy_eq_quad, energy_eq_quad]
    simpa [quad] using mul_nonneg (sq_nonneg ε) nn
  · simpa [SDD.Passes, sol, Spectral.dot, CutCertificate.total_finRange] using mul_self_nonneg τ

theorem cubic {α : Type} (L : Filter α) (n m : α → ℕ) :
    Asymptotics.IsBigO L (fun a => (cost (n a) (m a) : ℝ))
      (fun a => ((1 + m a + n a ^ 3 : ℕ) : ℝ)) := by
  apply bigO_of_le L 301
  intro a
  have h₁ : n a ≤ n a ^ 2 := Nat.le_self_pow (by decide) _
  have h₂ : n a ^ 2 ≤ n a ^ 3 := by
    cases h : n a with
    | zero => decide
    | succ k => exact Nat.pow_le_pow_right (by omega) (by decide)
  unfold cost
  omega

end
end UniformCut.RAM.Exact
