import Applications.Cut.Nonuniform.Batch.Bound

/-! A polynomial envelope in the input dimensions, entry bit bound,
trial count and length of the supplied tape. None of the parameters
depend on the values of those bits or on intermediate results. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


def extent (n b m k : ℕ) := n+GramRAM.limit n b+height b+m+k
def size (a : Input) := extent a.n a.bits a.m a.tape.length

structure Below (a : Input) (N : ℕ) : Prop where
  dim : a.n ≤ N
  limit : GramRAM.width a.toInput ≤ N
  height : height a.bits ≤ N
  trials : a.m ≤ N
  tape : a.tape.length ≤ N

theorem below (a : Input) : Below a (size a) := by
  unfold size extent
  constructor <;> first | omega | unfold GramRAM.width; omega

theorem Below.count_le (h : Below a n) : count a ≤ 4+2*(n*n)+n := by
  rw [count_eq]
  have := h.dim
  have := h.tape
  gcongr

theorem bound (h : Gram a) : budget a+1 ≤ 2000*(size a+1)^6 := by
  let N := size a
  obtain ⟨dim,k,b,m,_⟩ := below a
  have len := (below a).count_le
  have width : (factor a.A).1 ≤ 3*N*N :=
    (coordinates a).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 dim) k)
  have num : scales a ≤ N*N := (Radii.card_le (dist a)).trans (Nat.mul_le_mul dim dim)
  have terms := peak_le h dim b
  rw [time]
  apply le_trans (b := charges N N (4+2*(N*N)+N) (3*N*N) (N*N) (1000*(N+1)^2) N)
  · unfold charges
    gcongr
  · change _ ≤ 2000*(N+1)^6
    unfold charges
    ring_nf
    omega

theorem space_le (a : Input) : space a < 32*(size a+1)^3 := by
  let N := size a
  obtain ⟨dim,k,_,m,_⟩ := below a
  have len := (below a).count_le
  let L := 4+2*(N*N)+N
  apply lt_of_le_of_lt (b := GramRAM.top N N+N*N+1+L+L+N*N+N)
  · unfold space rows destination ceiling GramRAM.top GramRAM.floorPtr GramRAM.scratch
      GramRAM.column
    gcongr
  · change _ < 32*(N+1)^3
    unfold L GramRAM.top GramRAM.floorPtr GramRAM.scratch GramRAM.column
    ring_nf
    omega

theorem room (a : Input) (hw : Cslib.WordRAM.logWidth 11 (size a) ≤ w) : Fits w a := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (size a)
  apply (space_le a).trans_le
  apply le_trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h 3))
  rw [← pow_mul,show 32 = 2^5 from rfl,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold Cslib.WordRAM.logWidth at hw
  omega

end SC.BatchRAM
