import Algorithms.Laplacian.Solve.Accelerated.Live
import Algorithms.Laplacian.Solve.Theory.Tape
import Algorithms.Laplacian.Variants.Grid.Factor
import Algorithms.Laplacian.Variants.Grid.Online

/-! Build the factor sampled by the bounded dyadic law in a private
region. The caller retains the table of right-hand sides and gets an
absolute pointer to the packed factor. The proof needs only the draw and
scan limits, with no hypothesis on spectral quality. -/
noncomputable section
namespace GraphAlgorithms.Elim.Accelerated
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open Incidence Incidence.Machine

variable {n m w v h K : ℕ} {G : Graph n m} {x : Tape n m K}

def factorInput (G : Graph n m) (K : ℕ) :=
  Stream.parameters (Laplacian.problem G 0 0) (logCopies n K) K

def poolStart (h n m K : ℕ) := h+24+Stream.poolOffset n m (logCopies n K)

def factorRoom (n m K w : ℕ) := Stream.Wide n m (logCopies n K) 0 K w

def limit (n m K : ℕ) := drawLimit n m (logCopies n K) K

def factorCost (n m K : ℕ) := 10*Stream.buildTime n m (logCopies n K) K+6

def factorCode (h : ℕ) : Code real 6 :=
  Spill.runSlice h (.seq (.op (.const 0 (.word 0))) (Stream.buildFrom Stream.convert)) 7

theorem factorInput_length (G : Graph n m) (K : ℕ) :
    (factorInput G K).length = COO.width m+n+1+n+1+3 := by
  rw [factorInput,Stream.parameters,List.length_append,Refinement.size]
  rfl

theorem front_before (G : Graph n m) (K : ℕ) :
    (factorInput G K).length ≤ Stream.poolOffset n m (logCopies n K) := by
  rw [factorInput_length]
  simp only [Stream.poolOffset,Arena.pool,Arena.v,Arena.u]
  omega

theorem pool_fit (hw : factorRoom n m K w) :
    Stream.poolOffset n m (logCopies n K) + Discrete.count n m (logCopies n K) K < 2^w := by
  let r := logCopies n K
  have bound := Elimination.square_space (Stream.width_limits hw).2.1
  have cap := min_le_left ((n+1)*((m+n)*r)) (drawLimit n m r K)
  change Discrete.limit n m r K ≤ _ at cap
  change 64*(volume n m r+1)^2 ≤ 2^w at bound
  have le : volume n m r+1 ≤ (volume n m r+1)^2 := Nat.le_self_pow (by decide) _
  change Stream.poolOffset n m r + Discrete.count n m r K < 2^w
  simp only [Stream.poolOffset,Arena.pool,Arena.u,Arena.v,
    COO.width,COO.height,COO.weights,COO.columns,Discrete.count]
  unfold volume at *
  omega

private theorem compact_factor {s : D}
    (zero : s.regs 0 = .inl 0) (input : OutputsSlice s.mem 0 (factorInput G K))
    (pool : ∀ i, s.mem (Stream.poolOffset n m (logCopies n K)+i.val) =
      .inl (Random.binary _ (x i)).val)
    (hw : factorRoom n m K w) (ok : fast n m K (sampled G K x)) :
    ∃ t, ∃ F : Raw n n,
      ExecWithin w (Stream.buildFrom Stream.convert) s t (Stream.buildTime n m (logCopies n K) K-1) ∧
      Represents (sampled G K x).1 F ∧ slice 7 resultEnc w ⟨n,F⟩ t := by
  let r := logCopies n K
  let a := Laplacian.problem G 0 0
  let tickets := Random.stream (Random.binary _ ∘ x)
  obtain ⟨_,low,large,mul⟩ := Stream.width_limits hw
  obtain ⟨wide,old,fit,_⟩ := Radix.space a r low
  unfold factorInput Stream.parameters at input
  obtain ⟨sys,suffix⟩ := MatrixAlgorithms.split input
  rw [Refinement.size,zero_add,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at suffix
  have raw : Stream.raw (Radix.layout a r) tickets (Discrete.limit n m r K) s := by
    intro j hj
    rw [show tickets j = (Random.binary _ ∘ x) ⟨j,hj⟩ from Random.stream_at _ hj]
    exact pool ⟨j,hj⟩
  obtain ⟨u,pre,z,data,num,tape⟩ := Stream.convert_spec (a := a) zero sys suffix.1 suffix.2.1
    suffix.2.2.1 raw wide old fit (min_le_left _ _) large mul
  have valid := le_min (Discrete.run_cap G (logCopies_pos n K) tickets) ok.1
  obtain ⟨t,F,run,rep,out,_⟩ := Stream.buildFrom_spec G 0 0 (shift := 0)
    (fun _ => le_rfl) (logCopies_pos n K) hw tickets
    (pre.within.mono (Nat.le_add_left ..)) z data num tape valid
  refine ⟨_,F,run.mono ?_,rep,out⟩
  have hd := ok.1
  have hs := ok.2
  change Radix.allowance n m (logCopies n K) +
    Stream.extra n (Discrete.limit n m (logCopies n K) K) +
    274*(sampled G K x).1.draws + 7*(sampled G K x).2 - 1 ≤ _
  unfold Stream.buildTime
  omega

theorem factorCode_spec {s : Data real 6} (hw : factorRoom n m K w) (room : h+24+2^w ≤ 2^v)
    (input : OutputsSlice s.mem (h+24) (factorInput G K))
    (pool : ∀ i, s.mem (poolStart h n m K+i.val) = .inl (Random.binary _ (x i)).val)
    (ok : fast n m K (sampled G K x)) :
    ∃ t, ∃ F : Raw n n, ∃ q, ExecWithin v (factorCode h) s t (factorCost n m K) ∧
      Represents (sampled G K x).1 F ∧ t.regs 3 = .inl q ∧
      OutputsSlice t.mem q (Operator.cellsEnc.encode (cells F.ops F.pivot)) ∧
      h+24 ≤ q ∧ endFactor q n F.ops.length ≤ h+24+2^w ∧
      ∀ j, j < h ∨ h+24+2^w ≤ j → t.mem j = s.mem j := by
  let start : D := Spill.state 24 h s.mem
  have stored : OutputsSlice (start.set 0 (.inl 0)).mem 0 (factorInput G K) := by
    intro i hi
    rw [zero_add]
    exact input i hi
  have raw (i) : (start.set 0 (.inl 0)).mem (Stream.poolOffset n m (logCopies n K)+i.val) =
      .inl (Random.binary _ (x i)).val := by
    have data := pool i
    rw [poolStart,Nat.add_assoc (h+24)] at data
    exact data
  obtain ⟨d,F,run,rep,out⟩ := compact_factor rfl stored raw hw ok
  have job : ExecWithin (M := real) w (.seq (.op (.const 0 (.word 0))) (Stream.buildFrom Stream.convert)) start d
      (Stream.buildTime n m (logCopies n K) K) := by
    refine ((exec_word (Nat.two_pow_pos w)).within.seq run).mono ?_
    unfold Stream.buildTime Stream.extra
    omega
  obtain ⟨t,call,⟨q,ptr,_,_,fact,_⟩,area,keep⟩ := Spill.runSlice_spec (s := s) room job out
  obtain ⟨lo,hi⟩ := area q ptr
  change q+(Operator.cellsEnc.encode (cells F.ops F.pivot)).length ≤ _ at hi
  rw [Operator.cells_encode,List.length_cons,cells_length] at hi
  exact ⟨t,F,q,call,rep,ptr,fact,lo,by unfold endFactor; omega,keep⟩

end GraphAlgorithms.Elim.Accelerated
