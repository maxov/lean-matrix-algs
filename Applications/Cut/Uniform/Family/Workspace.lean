import Applications.Cut.Uniform.Family.Storage

/-! The numerical solver, sparse pricing and probe buffers all fit
in a polynomial range of addresses for every selectable scale. -/
noncomputable section
namespace UniformCut.RAM.Family.Dimensions
open GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence MatrixAlgorithms
open SparseTests Numerical.Board RAMLib.Growth GraphAlgorithms.Congestion.Network

theorem input : Log fun d => inputWidth d.b d.n d.m := by
  simp only [inputWidth,signWidth,Cslib.WordRAM.logWidth,← Nat.log2_eq_log_two]
  exact (((b_log.mul 5).add (Logarithmic.const 23)).max
    ((((n_poly.add m_poly).add b_poly).log.add (Logarithmic.const 1)).mul 8)).add (Logarithmic.const 1)

theorem private_bits : Log fun d => Pricing.privateBits d.n d.m (d.b+1) := by
  apply (Logarithmic.const 8).max
  apply Logarithmic.add _ (Logarithmic.const 1)
  apply Polynomial.log
  simp only [Pricing.workspace,SparseTests.RAM.last,SparseTests.RAM.dest,SparseTests.RAM.cols,
    SparseTests.RAM.rows]
  bound_dimensions

theorem update_bits : Log fun d => Pricing.updateBits d.n d.m (d.b+1) := by
  apply (Logarithmic.const 8).max
  apply Logarithmic.add _ (Logarithmic.const 1)
  apply Polynomial.log
  simp only [Pricing.updateSpace,SparseTests.RAM.offset,SparseTests.RAM.weightPtr,SparseTests.RAM.last,
    SparseTests.RAM.dest,SparseTests.RAM.cols,SparseTests.RAM.rows]
  bound_dimensions

theorem rate_at {p : Dimensions → ℕ} (hb : Poly p) :
    Poly fun d => rateBase d.n d.m (d.b+1) (p d) := by
  have hp := private_bits.pow_two
  simp only [rateBase,Pricing.upper,Pricing.arena]
  bound_dimensions

theorem rate : Poly fun d => rateBase d.n d.m (d.b+1) (base d.n d.m) := rate_at base_poly

theorem pool : Poly fun d => Walk.size d.n d.m (tickets d.n) := by
  have lev : Log fun d => levels d.n (tickets d.n) :=
    (bits_log.mul 4000).mono (fun d => by
      simpa only [Nat.zero_add,tickets] using levels_bound d.hn (Nat.zero_le (d.n^2)))
  have h := lev.poly
  unfold Walk.size Discrete.count Discrete.limit logCopies
  apply Polynomial.add
  · bound_dimensions
  apply Polynomial.mul (Polynomial.const 2)
  apply Polynomial.mono _ (fun _ => min_le_left _ _)
  bound_dimensions

theorem numerical_at {p : Dimensions → ℕ} (base : Poly p) :
    Poly fun d => reserve d.n d.m (d.b+1) (p d) := by
  have hr := rate_at base
  have hw := ticket_log.pow_two
  have hu := update_bits.pow_two
  have hp := pool
  have hi := bits_log.poly
  simp only [Numerical.Board.reserve,Assembly.bound,Assembly.front,Assembly.next,Assembly.buffer,Machine.Stream.frontSize,
    updateBase,sampleBase,walkSolver,diagonalAt,Walk.endAt,Walk.probesAt,poolAt,walkAt,
    Grid.Coordinates.count,Work.precision]
  bound_dimensions

theorem numerical : Poly fun d => reserve d.n d.m (d.b+1) (base d.n d.m) :=
  numerical_at base_poly

theorem required_poly : Poly fun d => required d.n d.m d.b := by
  simp only [required,Fintype.card_fin]
  exact input.pow_two.max numerical

end UniformCut.RAM.Family.Dimensions
