import Algorithms.Graph.Queries.Convert

/-! A forward product scatters a demand by owner and scales the totals
in place. Output order is level first, then the vertex enumeration. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Queries
open MatrixAlgorithms Kernel Indexed RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) {w p q r a x n k : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "enumV" => Fintype.equivFin V

def image (d : V → ℝ) (P : V → V) (v : V) :=
  scaleOf G P v * ∑ u ∈ block P v, d u

def column (d : V → ℝ) := fieldCells (COO.flatten d)
def forwardCells (ps : List (V → V)) (d : V → ℝ) := ps.flatMap (column ∘ image G d)

omit [DecidableEq V] in
@[simp] theorem column_length (d : V → ℝ) : (column d).length = N := fieldCells_length _

@[simp] theorem forward_length (ps : List (V → V)) (d : V → ℝ) :
    (forwardCells G ps d).length = ps.length*N := by
  induction ps <;> simp_all [forwardCells,Nat.add_mul,add_comm]

/-- Both columns lie below the first client cell. -/
structure Stored (ps : List (V → V)) (p q x : ℕ) (s : D) : Prop where
  left : p+ps.length*N ≤ x
  right : q+ps.length*N ≤ x
  factorsAt : OutputsSlice s.mem p (factors G ps)
  labelsAt : OutputsSlice s.mem q (owners ps)

section
variable {G} {ps : List (V → V)} {P : V → V}

theorem Stored.keep {b : ℕ} (h : Stored G ps p q x s)
    (hx : x ≤ b) (same : ∀ j, j < x → t.mem j = s.mem j) : Stored G ps p q b t :=
  ⟨h.left.trans hx,h.right.trans hx,
    Record.keepSlice h.factorsAt fun j _ hi => same j (hi.trans_le (by simpa using h.left)),
    Record.keepSlice h.labelsAt fun j _ hi => same j (hi.trans_le (by simpa using h.right))⟩

theorem Stored.uncons (h : Stored G (P::ps) p q x s) :
    Holds s p (weights G P) ∧ Indices s q (labels enumV P) ∧
      Stored G ps (p+N) (q+N) x s := by
  obtain ⟨l,r,fs,ks⟩ := h
  obtain ⟨f,rest⟩ := MatrixAlgorithms.split (l := fieldCells (weights G P)) (r := factors G ps) fs
  obtain ⟨k,tail⟩ := MatrixAlgorithms.split (l := Refinement.row enumV P) (r := owners ps) ks
  rw [fieldCells_length] at rest
  rw [Refinement.row_length] at tail
  rw [List.length_cons,Nat.succ_mul] at l r
  exact ⟨readFields f,(Refinement.row_at enumV).mp k,by omega,by omega,rest,tail⟩

end

theorem totals (P : V → V) (d : V → ℝ) :
    (fun i => weights G P i * scattered (labels enumV P) (COO.flatten d) 0 i) =
      COO.flatten (image G d P) := by
  funext j
  obtain ⟨v,rfl⟩ := (enumV).surjective j
  rw [scattered,← (enumV).sum_comp]
  simp [weights,labels,image,block,Finset.sum_filter,eq_comm]

def pushArgs (n q x a : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word n))) <|
  .seq (.op (.const 4 (.word a))) <| .seq (.op (.const 13 (.word a))) <|
  .seq (.op (.const 14 (.word n))) <| .seq (.op (.const 6 (.word x))) (.op (.const 7 (.word q)))

def push (n q x a : ℕ) : Block := .seq (pushArgs n q x a) scatterFresh

theorem push_spec {v : Vec n} {i : Fin n → Fin n} (wide : 1 < 2^w)
    (lo : q+n ≤ x) (src : x+n ≤ a) (room : a+n < 2^w)
    (ids : Indices s q i) (values : Holds s x v) :
    ∃ t, ExecWithin w (push n q x a) s t (15*n+14) ∧
      Holds t a (scattered i v 0) ∧ Outside s t a n := by
  have args : ∃ u, Exec w (pushArgs n q x a) s u 7 ∧
      Bounds u n ∧ u.regs 4 = .inl a ∧ u.regs 13 = .inl a ∧ u.regs 14 = .inl n ∧
      u.regs 6 = .inl x ∧ u.regs 7 = .inl q ∧ u.mem = s.mem :=
    ⟨_,thenDo 6 (exec_word wide) <| thenDo 5 (exec_word (by omega : n < 2^w)) <|
      thenDo 4 (exec_word (by omega : a < 2^w)) <| thenDo 3 (exec_word (by omega : a < 2^w)) <|
      thenDo 2 (exec_word (by omega : n < 2^w)) <| thenDo 1 (exec_word (by omega : x < 2^w))
        (exec_word (by omega : q < 2^w)),⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,start,h,dst,cur,len,ptr,key,mem⟩ := args
  obtain ⟨t,go,out,fr⟩ := scatterFresh_spec (v := v) (index := i) h dst cur len ptr key room
    (by omega) (by omega) (.inl src) (.inl (by omega))
    (fun j => (congrFun mem _).trans (values j)) (fun j => (congrFun mem _).trans (ids j))
  refine ⟨_,(start.seq go).within.mono ?_,out,
    fun j hj => (fr.mem j (by simp; omega)).trans (congrFun mem j)⟩
  omega

def forward (n x : ℕ) : ℕ → ℕ → ℕ → ℕ → Block
  | 0, _, _, _ => .skip
  | k+1, p, q, a => .seq (push n q x a) <| .seq (zipAt n p a a Scalar.mul.code)
      (forward n x k (p+n) (q+n) (a+n))

theorem forward_spec (ps : List (V → V)) (d : V → ℝ) (wide : 1 < 2^w)
    (h : Stored G ps p q x s) (data : OutputsSlice s.mem x (column d))
    (src : x+N ≤ a) (room : a+ps.length*N < 2^w) :
    ∃ t, ExecWithin w (forward N x ps.length p q a) s t (ps.length*(25*N+22)) ∧
      OutputsSlice t.mem a (forwardCells G ps d) ∧ ∀ j, j < a → t.mem j = s.mem j := by
  induction ps generalizing s p q a with
  | nil => exact ⟨s,⟨0,Nat.zero_le _,.skip⟩,by simp [forwardCells,OutputsSlice],fun _ _ => rfl⟩
  | cons P ps ih =>
    obtain ⟨f,ids,tail⟩ := h.uncons
    have l := tail.left
    have r := tail.right
    rw [List.length_cons,Nat.succ_mul] at room
    obtain ⟨u,run,vals,fr⟩ := push_spec (a := a) wide (by omega) src (by omega) ids (readFields data)
    have keep : Holds u p (weights G P) := fun i => (fr _ (by omega)).trans (f i)
    obtain ⟨v,scale,out,rest⟩ := zipAt_spec (r := a) multiply keep vals wide (by omega)
      (by omega) (by omega) (.inl (by omega)) (.inr le_rfl)
    rw [totals] at out
    have low (j) (hj : j < a) : v.mem j = s.mem j := (rest j (.inl hj)).trans (fr j (.inl hj))
    obtain ⟨t,more,answer,saved⟩ := ih (s := v) (a := a+N)
      (tail.keep le_rfl (fun j hj => low j (by omega)))
      (Record.keepSlice data (fun j _ hj => low j (by rw [column_length] at hj; omega)))
      (by omega) (by omega)
    rw [List.length_cons,forward,Nat.succ_mul]
    refine ⟨_,(run.seq (scale.within.seq more)).mono ?_,?_,
      fun j hj => (saved j (by omega)).trans (low j hj)⟩
    · omega
    change OutputsSlice _ _ (column (image G d P) ++ forwardCells G ps d)
    apply joinSlices
    · exact Record.keepSlice out.cells fun j _ hi => saved j (by simpa using hi)
    rwa [column_length]

end GraphAlgorithms.Congestion.Network.Queries
