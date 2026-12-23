import Algorithms.Laplacian.Sampling.Quantile.Weighted
import Computation.Random.Sampling.Words.Client

/-! Read the draw count, grid resolution and score vector. The random
source packs b independent fair bits for each draw. The two programs
share the packed buffer and the consumer returns a length-prefixed list. -/
noncomputable section
namespace GraphAlgorithms.Quantile.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
variable {n k b w : ℕ} {v : Vec n} {s : D}

def prefixCells (k b : ℕ) (v : Vec n) : Cells :=
  .inl k :: .inl (2^b) :: vectorEnc.encode (List.ofFn v)

def tapeBase (n : ℕ) := 3+n

theorem prefix_length (k b : ℕ) (v : Vec n) :
    (prefixCells k b v).length = tapeBase n := by
  rw [prefixCells,List.length_cons,List.length_cons,vector_length,tapeBase]
  omega

private def locate : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word 2))) <|
  .seq (.op (.const 15 (.word 3))) <| .seq (.op (.load 16 0)) <|
  .seq (.op (.load 17 1)) <| .seq (.op (.alu .toField 17 ![17])) <|
  .seq (.op (.load 2 2)) <| .seq (.op (.alu .wordAdd 5 ![15,2])) <|
  .seq (.op (.alu .wordAdd 4 ![5,16])) (.op (.copy 6 4))

private theorem locate_spec (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (prefixCells k b v)) (room : tapeBase n+k < 2^w)
    (wide : 2^b < 2^w) :
    ∃ d, Exec w locate s d 10 ∧ DrawArgs d n k (2^b) 3 (tapeBase n) (tapeBase n+k) ∧
      Holds d 3 v ∧ d.mem = s.mem := by
  rw [prefixCells,outputsSlice_cons,outputsSlice_cons,vector_slice] at data
  obtain ⟨count,radix,size,values⟩ := data
  unfold tapeBase at room
  have hk : k < 2^w := by omega
  have hn : n < 2^w := by omega
  exact ⟨_,thenDo 9 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 8 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 7 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 6 (exec_read (a := 0) (v := .inl k) (by exact zero) (by exact count) (by omega)
      (decide_eq_true hk)) <|
    thenDo 5 (exec_read (a := 1) (v := .inl (2^b)) rfl (by exact radix) (by omega)
      (decide_eq_true wide)) <|
    thenDo 4 (exec_toField (i := 2^b) rfl wide) <|
    thenDo 3 (exec_read (a := 2) (v := .inl n) rfl (by exact size) (by omega)
      (decide_eq_true hn)) <|
    thenDo 2 (exec_wordAdd (u := 3) (v := n) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := 3+n) (v := k) rfl rfl room)
      (exec_copy (n := 3+n+k) rfl room),
    ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,values,rfl⟩

def sample : Block := .seq locate weighted

def width (n k b : ℕ) := Cslib.WordRAM.logWidth 8 (n+k+2^b)

def client (k b : ℕ) (v : Vec n) : Words.Client 24 where
  front := prefixCells k b v
  program := sample.program 18
  fuel := 10+drawTime n k+1
  base := tapeBase n
  count := k
  bits := b

theorem input_fits (v : Vec n) (hw : width n k b ≤ w) :
    InputFits w (prefixCells k b v) := by
  have cap := (space_of_width hw).2
  have rb := Nat.two_pow_pos b
  refine ⟨by rw [prefix_length,tapeBase]; omega,?_⟩
  intro x hx
  rw [prefixCells,vector_cells] at hx
  simp only [List.mem_cons,List.mem_ofFn] at hx
  rcases hx with rfl|rfl|rfl|⟨i,rfl⟩
  · exact decide_eq_true (by omega : k < 2^w)
  · exact decide_eq_true (by omega : 2^b < 2^w)
  · exact decide_eq_true (by omega : n < 2^w)
  rfl

theorem sampled (hn : 0 < n) (nn : ∀ e, 0 ≤ v e) (pos : 0 < ∑ e, v e)
    (hw : width n k b ≤ w) {t : Words.State}
    (written : Words.Written (tapeBase n) k b (Words.start (tapeBase n) k b) t) :
    let c := client k b v
    let picks := ticket hn v ∘ Words.words (tapeBase n) k b t
    ∃ j, ExecutesSlice w c.program (c.entry t) (indexEnc.encode (indices picks)) j ∧
      j ≤ c.fuel ∧ ∀ i, 0 < v (picks i) := by
  obtain ⟨wide,cap⟩ := space_of_width hw
  have rb := Nat.two_pow_pos b
  have room : tapeBase n+k+n+1+k < 2^w := by unfold tapeBase; omega
  have radix : 2^b < 2^w := by omega
  obtain ⟨d,start,h,data,mem⟩ := locate_spec (s := Words.shared (prefixCells k b v) t) rfl
    (Words.front_slice _ _) (by omega : tapeBase n+k < 2^w) radix
  let x := Words.words (tapeBase n) k b t
  obtain ⟨u,⟨j,hj,read⟩,out,ok,_,_,_,ret,_⟩ := weighted_spec h data hn nn pos x
    (fun i => (congrFun mem _).trans (Words.buffer_at (prefix_length k b v).le written i))
    (by unfold tapeBase; omega) le_rfl room radix
  have res : slice 18 indexEnc w (indices (ticket hn v ∘ x)) u := by
    refine ⟨_,ret,by omega,by rw [index_length]; omega,out,?_⟩
    intro a ha
    rw [index_cells] at ha
    simp only [List.mem_cons,List.mem_ofFn] at ha
    rcases ha with rfl|⟨i,rfl⟩
    · exact decide_eq_true (by omega : k < 2^w)
    exact decide_eq_true ((ticket hn v (x i)).isLt.trans (by omega : n < 2^w))
  have pc : sample.size < 2^8 := by decide
  exact ⟨_,res.halt (start.seq read) (pc.trans_le (Nat.pow_le_pow_right (by decide) wide)),
    Nat.add_le_add_right (Nat.add_le_add_left hj 10) 1,ok⟩

/-- Transfer the law on independent tickets to the actual bit source and
the returned index list. Both halts are included in the bound. -/
theorem sample_bits (hn : 0 < n) (nn : ∀ e, 0 ≤ v e) (pos : 0 < ∑ e, v e)
    (hw : width n k b ≤ w) (good : (Fin k → Fin n) → Prop) {δ : ℝ}
    (risk : Random.mean (fun x : Words.Buffer k b => Random.miss (good (ticket hn v ∘ x))) ≤ δ) :
    InputFits w (prefixCells k b v) ∧
    (client k b v).Guarantee .bit w (9*n+k*(10*Nat.clog 2 n+6*b+26)+27) (b*k) δ
      (fun out => ∃ y : Fin k → Fin n, out = indexEnc.encode (indices y) ∧
        (∀ i, 0 < v (y i)) ∧ good y) := by
  have cap := (space_of_width hw).2
  have rb := Nat.two_pow_pos b
  refine ⟨input_fits v hw, Words.Client.verify _ _
    (by change tapeBase n+k < 2^w; unfold tapeBase; omega)
    (by change 2^b < 2^w; omega)
    (by change (6*b+4+5)*k+3+(10+drawTime n k+1) ≤ _; unfold drawTime; apply le_of_eq; ring)
    le_rfl _ risk ?_⟩
  intro t written yes
  obtain ⟨j,run,time,positive⟩ := sampled hn nn pos hw written
  exact ⟨_,j,run,time,_,rfl,positive,yes⟩

end GraphAlgorithms.Quantile.Machine
