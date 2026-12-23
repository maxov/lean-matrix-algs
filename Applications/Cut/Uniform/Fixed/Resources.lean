import Applications.Cut.Uniform.Fixed.Program
import Applications.Cut.Uniform.Family.Bounds

/-! Shared width and clock. The width must cover the reference block
placements used in the proof as well as the actual fixed code. The
clock includes two simulations and the eight connecting instructions. -/
noncomputable section
namespace UniformCut.RAM.Fixed
open GraphAlgorithms MatrixAlgorithms RAMLib Work
open RAMLib.Parameters (Linked Word time width)
open GraphAlgorithms.Congestion.Network
open RAMLib.Online
open Family (Dimensions)
open Online.Flat
open Cslib.GenericRAM.Algebraic
variable {r w : ℕ} {s : Online.Source}
open RAMLib.Growth

structure Space (d : Dimensions) (w : ℕ) : Prop where
  wide : 2^1 < 2^w
  saved : savedEnd (offset d.n) d.n d.m < 2^w
  scale : Family.largest d.n+2 < 2^w
  tickets : ticketWidth (Fintype.card (Fin d.n)) ≤ w
  input : inputWidth d.b (Fintype.card (Fin d.n)) (Fintype.card (Fin d.m)) ≤ w
  price : Numerical.Board.reserve (Fintype.card (Fin d.n)) (Fintype.card (Fin d.m))
    (d.b+1) (offset d.n) < 2^w
  first : (before d.n).size < 2^w
  last : (after d.n d.m d.b).size < 2^w

open Family.Dimensions

theorem after_size : Poly fun d => (after d.n d.m d.b).size := by
  simp only [after,Flat.Block.size,Family.installAt_size,Fintype.card_fin]
  apply Polynomial.add (.const _)
  exact ((bits_log.poly.mul (.const Family.iterationSize)).add (.const Family.fixedSize)).mono
    (fun _ => Family.play_size ..)

theorem resources (P : Program r) (k : ℕ) :
    ∃ D : ℕ, ∀ d : Dimensions, let w := D*bits d.n
      width d.n k ≤ w ∧ P.code.size < 2^w ∧ Space d w := by
  have here : Poly (fun d => offset d.n) := (offset_word hn).poly
  have saved : Poly fun d => savedEnd (offset d.n) d.n d.m :=
    ((here.add n_poly).add coo).add m_poly
  have scale : Poly fun d => Family.largest d.n+2 := (bits_log.mul 13).poly.add (.const _)
  have first : Poly fun d => (before d.n).size := by
    simp only [before,Family.sign_size]
    exact .const _
  have bound := ((((((saved.max scale).max (numerical_at here)).max first).max after_size).max
    (Polynomial.const P.code.size)).max ((input.max ticket_log).max (bits_log.mul k)).pow_two)
  obtain ⟨D,h⟩ := Parameters.fits bound
  refine ⟨D,fun d => ?_⟩
  let w := D*bits d.n
  have ok := h d w le_rfl
  simp only [max_lt_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨hs,hb⟩,hp⟩,hf⟩,hl⟩,code⟩,size⟩ := ok
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp size
  obtain ⟨⟨u,t⟩,calcWidth⟩ := (max_lt_iff.mp le).imp_left max_lt_iff.mp
  refine ⟨calcWidth.le,code,by change 2 < 2^w; omega,hs,hb,?_,?_,?_,hf,hl⟩
  · simpa only [Fintype.card_fin] using t.le
  · simpa only [Fintype.card_fin] using u.le
  · simpa only [Fintype.card_fin] using hp

def budget (k n m : ℕ) := time n k * Family.clock n m + time n k
def clock (k n m : ℕ) := 7 + (budget k n m + (1 + budget k n m))

set_option exponentiation.threshold 4096 in
theorem clock_bound (k n m : ℕ) (hn : 2 ≤ n) :
    clock k n m + 9 ≤ (n+m)*bits n^(2*k+2599) := by
  have two := bits_two hn
  have one := bits_pos n
  have slow : time n k ≤ bits n^(2*k) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    change bits n + 1 ≤ _
    rw [sq]
    have := Nat.mul_le_mul_left (bits n) two
    omega
  let t := (n+m)*bits n^(2*k+2594)
  have cost : time n k * Family.clock n m ≤ t := by
    unfold Family.clock t
    rw [Nat.pow_add (bits n) (2*k) 2594,Nat.mul_left_comm (n+m) (bits n^(2*k))]
    exact Nat.mul_le_mul_right _ slow
  have nonzero : 1 ≤ time n k := Parameters.one_le_time
  have large : 1 ≤ Family.clock n m := Nat.mul_pos (by omega) (Nat.pow_pos one)
  have := Nat.le_mul_of_pos_right (time n k) large
  have big : t*2^5 ≤ (n+m)*bits n^(2*k+2599) := by
    unfold t
    rw [Nat.mul_assoc (n+m),show 2*k+2599 = 2*k+2594+5 by omega,Nat.pow_add (bits n) (2*k+2594) 5]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left two 5))
  unfold clock budget
  omega

end UniformCut.RAM.Fixed
