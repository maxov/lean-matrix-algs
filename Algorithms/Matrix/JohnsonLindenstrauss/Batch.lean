import Algorithms.Matrix.JohnsonLindenstrauss.Generated
import Algorithms.Matrix.RowMajor.Product
import Algorithms.Matrix.RowMajor.Fit

/-! Project all input points using one random matrix. Each point occupies a
row. The returned matrix has one row per input point. -/
noncomputable section
namespace MatrixAlgorithms.JL.Batch
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel SC
variable {m n k w : ℕ} {s : D} {A : Dense.Mat m n} {σ : Fin n → Fin k → Bool}

def task (A : Dense.Mat m n) (σ : Fin n → Fin k → Bool) : Dense.Product :=
  ⟨⟨m,n,A⟩,k,matrix σ⟩

def front (A : Dense.Mat m n) (k : ℕ) :=
  Dense.tableEnc.encode ⟨m,n,A⟩ ++ [Sum.inl (β := ℝ) k]

def base (m n : ℕ) := 3+m*n+3
def last (m n k : ℕ) := base m n+n*k+3+m*k

def locate : Block :=
  .seq Dense.tableHeader <| .seq (.op (.load 14 5)) <| .seq (.op (.load 13 1)) <|
  .seq (.op (.copy 4 5)) <| .seq (.op (.alu .wordMul 2 ![13,14]))
    (.op (.alu .toField 16 ![1]))

theorem locate_spec (zero : s.regs 0 = .inl 0) (input : OutputsSlice s.mem 0 (front A k))
    (hn : n < 2^w) (hk : k < 2^w) (room : last m n k < 2^w) :
    ∃ t, Exec w locate s t 10 ∧ Bounds t (n*k) ∧ t.regs 4 = .inl (3+m*n) ∧
      t.regs 13 = .inl n ∧ t.regs 14 = .inl k ∧ t.regs 16 = .inr 1 ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (Dense.tableEnc.encode ⟨m,n,A⟩) ∧ t.mem = s.mem := by
  unfold front at input
  obtain ⟨fst,snd⟩ := splitCells input
  rw [Dense.table_length,zero_add,outputsSlice_cons] at snd
  have stored := Dense.table_slice.mp fst
  unfold last base at room
  have cap : 3+m*n < 2^w := by omega
  obtain ⟨d,run,h,eq⟩ := Dense.header_spec zero stored cap
  refine ⟨_,thenDo 5 run <|
    thenDo 4 (exec_read h.next ((congrFun eq _).trans snd.1) cap (decide_eq_true hk)) <|
    thenDo 3 (exec_read (a := 1) (v := .inl n) (by exact h.one)
      (by exact (congrFun eq _).trans stored.cols) (by omega) (decide_eq_true hn)) <|
    thenDo 2 (exec_copy (n := 3+m*n) (by exact h.next) cap) <|
    thenDo 1 (exec_wordMul (i := n) (j := k) rfl rfl hn hk (by omega))
      (exec_toField (i := 1) (by exact h.one) (by omega)),⟨h.one,rfl⟩,rfl,rfl,rfl,?_,
    h.zero,fun j hj => (congrFun eq _).trans (fst j hj),eq⟩
  change Sum.inr (α := ℕ) ((1:ℕ):ℝ) = .inr 1
  simp

def prepare : Block := .seq locate (.seq Dense.writeHeader convertSigns)

theorem prepare_spec (zero : s.regs 0 = .inl 0) (input : OutputsSlice s.mem 0 (front A k))
    (bits : BitsAt s (base m n) σ)
    (hm : m < 2^w) (hn : n < 2^w) (hk : k < 2^w) (room : last m n k < 2^w)
    (fit : m*k*n < 2^w) :
    ∃ t, Exec w prepare s t (10+(6+(1+(n*k*10+2)))) ∧
      Dense.Product.ready w (task A σ) t ∧ Writes w prepare s (3+m*n) (3+n*k) := by
  obtain ⟨d,go,bounds,ptr,rows,cols,unit,z,fst,eq⟩ := locate_spec zero input hn hk room
  unfold last base at room
  obtain ⟨u,put,out,reg,mem⟩ := Dense.writeHeader_spec bounds ptr rows cols hn hk (by omega)
  have tape : BitsAt u (base m n) σ := by
    intro i j
    exact (mem _ (.inr (by unfold base; omega))).trans ((congrFun eq _).trans (bits i j))
  have h : Bounds u (n*k) := ⟨(reg _ (by decide)).trans bounds.one,(reg _ (by decide)).trans bounds.len⟩
  obtain ⟨t,conv,writes,data,keep,rest⟩ := convertSigns_spec h out.base
    ((reg 16 (by decide)).trans unit) tape (by omega : 1 < 2^w) (by omega)
  refine ⟨t,go.seq (put.seq conv),⟨(keep _ (by decide)).trans ((reg _ (by decide)).trans z),
    ?_,hm,hn,hk,room,fit⟩,?_⟩
  swap
  · have wr := Dense.writeHeader_writes bounds ptr rows cols hn hk
      (by omega : 3+m*n+3+n*k < 2^w)
    refine AtOps.seq go.within (WritesIn.read (by decide))
      ((WritesIn.seq put.within wr writes).mono ?_)
    intro i hi
    simp only [Set.mem_union,Set.mem_Ico] at hi ⊢
    omega
  change OutputsSlice t.mem 0 (Dense.tableEnc.encode ⟨m,n,A⟩ ++ Dense.tableEnc.encode ⟨n,k,matrix σ⟩)
  apply joinSlices
  · intro i hi
    have old := fst i hi
    rw [Dense.table_length] at hi
    change i < 3+m*n at hi
    rw [zero_add]
    exact (rest _ (.inl (by omega))).trans ((mem _ (.inl hi)).trans (by simpa using old))
  rw [Dense.table_length,zero_add,Dense.table_slice]
  change Dense.Stored t (3+m*n) _
  exact ⟨(rest _ (.inl (by omega))).trans out.rows,(rest _ (.inl (by omega))).trans out.cols,
    (rest _ (.inl (by omega))).trans out.len,data⟩

def Accurate (A : Dense.Mat m n) (Y : Dense.Mat m k) (ε : ℝ) :=
  ∀ i j, |energy (Y i - Y j)/k - energy (A i - A j)| ≤ ε*energy (A i - A j)

def transposeSigns (n k : ℕ) : (Fin n → Fin k → Bool) ≃ (Fin k → Fin n → Bool) :=
  ⟨Function.swap,Function.swap,fun _ => rfl,fun _ => rfl⟩

theorem law (A : Dense.Mat m n) {ε δ : ℝ}
    (he : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ) (hk : rows (m^2) ε δ ≤ k) :
    risk (fun σ : Fin n → Fin k → Bool => Accurate A (A * matrix σ) ε) ≤ δ := by
  let P (ω : Fin k → Fin n → Bool) := ∀ q : Fin m × Fin m,
    |energy (project ω (A q.1 - A q.2))/k - energy (A q.1 - A q.2)| ≤ ε*energy (A q.1 - A q.2)
  have jl : risk P ≤ δ := project_family (fun q : Fin m × Fin m => A q.1 - A q.2) he small hd
    (k := k) (by rw [Fintype.card_prod,Fintype.card_fin,←sq]; exact hk)
  have same : risk (P ∘ transposeSigns n k) = risk P :=
    av_equiv (transposeSigns n k) _ _ (fun _ => rfl)
  refine le_trans (risk_mono ?_) (same.trans_le jl)
  intro σ ok i j
  have eq : (A * matrix σ) i - (A * matrix σ) j =
      project (transposeSigns n k σ) (A i - A j) := by
    rw [← matrix_apply, Matrix.mulVec_sub]
    ext l
    simp only [Pi.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, matrix,
      Matrix.of_apply, transposeSigns, Equiv.coe_fn_mk, Function.swap, mul_comm (sg _)]
  rw [eq]
  exact ok (i,j)

def program : Block := .seq prepare Dense.Product.program

def fuel (m n k : ℕ) := 20*(m*k*n) + 4*(m*k) + 10*(n*k) + 52

def width (m n k : ℕ) := Cslib.WordRAM.logWidth 8 (last m n k + m*k*n + m+n+k)

def client (A : Dense.Mat m n) (k : ℕ) : Words.Client 24 where
  front := front A k
  program := program.program 16
  fuel := fuel m n k
  base := base m n
  count := n*k
  bits := 1

theorem front_length (A : Dense.Mat m n) (k : ℕ) : (front A k).length ≤ base m n := by
  rw [front,List.length_append,Dense.table_length,List.length_singleton]
  change 3+m*n+1 ≤ 3+m*n+3
  omega

theorem generated (A : Dense.Mat m n) (hw : width m n k ≤ w) {t : Words.State}
    (written : Words.Written (base m n) (n*k) 1 (Words.start (base m n) (n*k) 1) t) :
    let c := client A k
    let σ := signLayout n k (Words.words (base m n) (n*k) 1 t)
    ∃ j, ExecutesSlice w c.program (c.entry t)
      (Dense.tableEnc.encode ⟨m,k,A * matrix σ⟩) j ∧ j ≤ c.fuel := by
  obtain ⟨wide,cap⟩ := space_of_width hw
  have pc : program.size < 2^8 := by decide
  obtain ⟨d,start,ready,_⟩ := prepare_spec (s := Words.shared (front A k) t)
    rfl (Words.front_slice _ _) (sign_at (front_length A k) written)
    (by omega : m < 2^w) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u,⟨j,le,run⟩,out,_⟩ := Dense.Product.compute ready
  refine ⟨_,out.halt (start.seq run) (pc.trans_le (Nat.pow_le_pow_right (by decide) wide)),?_⟩
  change j ≤ 4*(m*k)+m*k*n*20+32 at le
  change 10+(6+(1+(n*k*10+2)))+j+1 ≤ fuel m n k
  unfold fuel
  omega

theorem input_fits (A : Dense.Mat m n) (hw : width m n k ≤ w) :
    InputFits w (front A k) := by
  have cap := (space_of_width hw).2
  unfold last base at cap
  refine ⟨(front_length A k).trans (by unfold base; omega),?_⟩
  intro x hx
  rw [front,List.mem_append,List.mem_singleton] at hx
  rcases hx with hx|rfl
  · exact (Dense.table_fits A (by omega : m < 2^w) (by omega) (by omega)).2 _ hx
  exact decide_eq_true (by omega : k < 2^w)

/-- One call, one source tape, one contiguous result for the whole cloud.
Read squared distances by dividing the squared differences by k. -/
theorem project_all (A : Dense.Mat m n) {ε δ : ℝ}
    (he : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ) (hk : rows (m^2) ε δ ≤ k)
    (hw : width m n k ≤ w) :
    InputFits w (front A k) ∧
    (client A k).Guarantee .word w (20*(m*k*n)+4*(m*k)+16*(n*k)+55) (n*k) δ
      (fun out => ∃ Y : Dense.Mat m k,
        out = Dense.tableEnc.encode ⟨m,k,Y⟩ ∧ Accurate A Y ε) := by
  have cap := (space_of_width hw).2
  unfold last base at cap
  refine ⟨input_fits A hw,?_⟩
  refine Words.Client.verify _ _
    (by change base m n+n*k < 2^w; unfold base; omega)
    (by change 2^1 < 2^w; omega)
    (by change 6*(n*k)+3+fuel m n k ≤ _; unfold fuel; omega)
    (by change 1*(n*k) ≤ n*k; simp)
    (fun x => Accurate A (A * matrix (signLayout n k x)) ε) ?_ ?_
  · exact (Random.mean_equiv (signLayout n k) (fun _ => rfl)).trans_le (law A he small hd hk)
  intro t written yes
  obtain ⟨j,run,le⟩ := generated A hw written
  exact ⟨_,j,run,le,_,rfl,yes⟩

end MatrixAlgorithms.JL.Batch
