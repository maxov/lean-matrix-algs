import Applications.Cut.Uniform.SparseTests.Owners.Incumbent
import Applications.Cut.Uniform.SparseTests.Pricing.Run
import Applications.Cut.Uniform.SparseTests.Pricing.Update

/-! The private tables of the pricing machine scale with the graph,
while selection, pricing and updating each have fixed code size. -/
noncomputable section
namespace UniformCut.SparseTests
open MatrixAlgorithms RAMLib RAMLib.Algebraic
variable (n m b p : ℕ)

theorem Pricing.price_size (i j k : ℕ) : (Pricing.price i j k p).size = (Pricing.price 0 0 0 0).size := by
  simp only [Pricing.price,Pricing.quoteAt,Registers.size,Spill.runSlice,Spill.runAt,Cslib.Program.Code.size]
  rfl

theorem Pricing.update_size (d : ℕ) (K : ℚ) :
    (Pricing.update n m b p d K).size = (Pricing.update 0 0 0 0 0 0).size := by
  simp only [Pricing.update,Pricing.applyUpdate,Spill.runSlice,Spill.runAt,
    Registers.size,Cslib.Program.Code.size]
  rfl

theorem Owners.choose_size (p : ℕ) :
    (Owners.choose n m b p).size = (Owners.choose 0 0 0 0).size := by rfl

end UniformCut.SparseTests
