import Applications.Cut.Uniform.SparseTests.Owners.Resident
import Applications.Cut.Uniform.SparseTests.Pricing.Weights

/-! Reserve persistent unit weights immediately after the clipped edge
array. The scratch region above them can be reused on later turns. -/
noncomputable section
namespace UniformCut.SparseTests.Pricing
open MatrixAlgorithms RAMLib RAMLib.Algebraic Owners
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w v : ℕ} {s : D} {a : Input} {u : Vec a.m}
local notation "N" => a.m+a.q
local notation "Z" => List.length (pairs a)
local notation "P" => start a.n a.m a.k

def arena (n m k v : ℕ) := v+m+(m+k*n)

def upper (n m k v : ℕ) := arena n m k v + 24 + 2^(privateBits n m k)

def first (n m k v : ℕ) : Block :=
  .seq (weights m (v+m)) (price m (v+m) v (arena n m k v))

def firstTime (n m k : ℕ) :=
  4*(m+k*n)+8 + cost (m+k*n) m (m*(1+2*k))

def unitPrice (a : Input) (u : Vec a.m) :=
  (RAM.stream (pairs a) u).price (Vector.normalized (fun _ => 1))

structure FirstResult (w v : ℕ) (a : Input) (u : Vec a.m) (s : D) : Prop where
  packed : Packed w a s
  selected : Selected a u s
  weights : Holds s (v+a.m) (fun _ : Fin (a.m+a.q) => (1:ℝ))
  region : ∀ j, s.regs 3 = .inl j → arena a.n a.m a.k v+24 ≤ j ∧
    j+1+a.m ≤ upper a.n a.m a.k v
  quoted : slice 3 vectorEnc w (List.ofFn (unitPrice a u)) s

theorem first_spec (h : Packed w a s) (idx : Selected a u s) (data : Holds s v u)
    (safe : limit a.n a.m a.k ≤ v) (room : upper a.n a.m a.k v < 2^w)
    (small : a.q ≤ a.k*a.n) :
    ∃ t, ExecWithin w (first a.n a.m a.k v) s t (firstTime a.n a.m a.k) ∧
      FirstResult w v a u t ∧ t.regs 8 = s.regs 8 ∧
      ∀ j, j < v+a.m → t.mem j = s.mem j := by
  let b := arena a.n a.m a.k v
  let stream := RAM.stream (pairs a) u
  have fit : b+24+2^(privateBits a.n a.m a.k) < 2^w := room
  have power := Nat.two_pow_pos (privateBits a.n a.m a.k)
  have base : b = v+a.m+(a.m+a.k*a.n) := rfl
  have slots := pairs_extent a
  obtain ⟨d,init,ones,keep,key,tests,ptr⟩ := weights_spec (m := a.m) h.tests
    (by omega : 1 < 2^w) (by omega : v+a.m+(N) < 2^w)
  obtain ⟨p,addr,_,_,cells,valid⟩ := h.coords
  have eq := Sum.inl.inj (addr.symm.trans h.ptr)
  subst p
  have shape : Before (v+a.m) v P b (N) a.m Z := ⟨by omega,by omega,by omega⟩
  have input : Sources (v+a.m) v P stream (fun _ => 1) d := by
    refine ⟨ones,fun i => (keep _ (by omega)).trans (data i),?_⟩
    apply Record.keepSlice (show OutputsSlice s.mem P (coords stream) from cells)
    intro j _ hj
    rw [coord_length] at hj
    exact keep j (by omega)
  have size := pairs_bound a
  obtain ⟨t,run,ans,region,out,num,ret,score,fr⟩ := price_spec input (tests.trans h.tests) (ptr.trans h.ptr)
    shape valid (le_max_left ..) (workspace_lt small size) fit
  have budget : 4*(N)+8 + cost (N) a.m Z ≤ firstTime a.n a.m a.k := by
    unfold firstTime cost time
    omega
  have low (j) (hj : j < v+a.m) : t.mem j = s.mem j :=
    (fr j (by omega)).trans (keep j (by omega))
  have same := out.trans key
  refine ⟨_,(init.seq run).mono budget,⟨h.keep (num.trans tests) (ret.trans ptr)
    (fun j hj => low j (by omega)),?_,fun i => (fr _ (by omega)).trans (ones i),region,ans⟩,same,low⟩
  obtain ⟨ne,ok,value⟩ := idx
  exact ⟨ne,same.trans ok,score.trans ((Frame.saved init 19 (by rfl)).trans value)⟩

end UniformCut.SparseTests.Pricing
