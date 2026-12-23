import Computation.RAM.AccessSet
import Algorithms.Matrix.JohnsonLindenstrauss.Execution
import Algorithms.Matrix.RowMajor.MulVec
import Algorithms.Matrix.RowMajor.Output
import Algorithms.Matrix.RowMajor.Signs

/-! A shared sign buffer. The consumer converts a single contiguous tape
in place, then applies the resulting matrix. Both the coefficients and the
input vector survive the call and can serve further products. -/
noncomputable section
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {n k p w : ℕ}

namespace JL
open SC
variable {s : D} {ω : Fin k → Fin n → Bool} {v : Vec n}

def matrix (ω : Fin k → Fin n → Bool) : Dense.Mat k n := Matrix.of fun i j => sg (ω i j)

theorem matrix_apply (ω : Fin k → Fin n → Bool) (v : Vec n) :
    (matrix ω).mulVec v = project ω v := by
  ext j
  rw [project_eq]
  rfl

private def convertCell : Block :=
  .seq (loadAt 8 10 4 3) <| .seq (.op (.alu .toField 8 ![8])) <|
  .seq (.op (.alu .add 8 ![8,8])) (.op (.alu .sub 8 ![8,16]))

def convertSigns := update convertCell

def BitsAt (s : D) (p : ℕ) (ω : Fin k → Fin n → Bool) :=
  ∀ (i : Fin k) (j : Fin n), s.mem (p+i.val*n+j.val) = .inl (ω i j).toNat

theorem convertSigns_spec (header : Bounds s (k*n)) (base : s.regs 4 = .inl p)
    (unit : s.regs 16 = .inr 1) (bit : BitsAt s p ω)
    (wide : 1 < 2^w) (room : p+k*n < 2^w) :
    ∃ t, Exec w convertSigns s t (1+(k*n*10+2)) ∧
      Writes w convertSigns s p (k*n) ∧ Holds t p (Dense.flat (matrix ω)) ∧
      Keep s t ∧ Outside s t p (k*n) := by
  apply update_spec (b := 5) header base (by omega) room.le rfl
  intro l d h
  let x := ω l.divNat l.modNat
  have atBit : s.mem (p+l.val) = .inl x.toNat := by
    have eq : p+l.val = p+l.divNat.val*n+l.modNat.val := by
      have e := congrArg Fin.val (finProdFinEquiv.apply_symm_apply l)
      change l.modNat.val + n*l.divNat.val = l.val at e
      rw [mul_comm l.divNat.val,add_assoc,add_comm (n*_),e]
    rw [eq]
    exact bit l.divNat l.modNat
  have valid := (Bool.toNat_le x).trans_lt wide
  have load := exec_loadWordAt (dst := 8) (tmp := 10) ((h.keep _ (by decide)).trans base)
    h.idx (by omega : p+l.val < 2^w) valid ((h.rest _ (.inr le_rfl)).trans atBit)
  have one := (h.keep _ (by decide)).trans unit
  refine ⟨_,load.seq <| thenDo 2 (exec_toField (i := x.toNat) rfl valid) <|
    thenDo 1 (exec_add (x := (x.toNat:ℝ)) (y := (x.toNat:ℝ)) rfl rfl)
      (exec_sub (x := (x.toNat:ℝ)+x.toNat) (y := 1) rfl (by exact one)),?_,h.idx,?_,rfl⟩
  · change Sum.inr (α := ℕ) ((x.toNat:ℝ)+x.toNat-1) = .inr (sg x)
    cases x <;> norm_num [sg]
  intro j hj
  obtain ⟨_,h8,_,h10,_⟩ := protected_ne hj
  simp [Data.set,h8,h10]

def front (k : ℕ) (v : Vec n) : Cells := .inl k :: vectorEnc.encode (List.ofFn v)
def base (n : ℕ) := 2+n
def offset (k n : ℕ) := base n+k*n
def extent (k n : ℕ) := offset k n+1+k

theorem front_length (k : ℕ) (v : Vec n) : (front k v).length = base n := by
  rw [front, List.length_cons, vector_length, base]
  omega

private def locate : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 5 (.word 2))) <|
  .seq (.op (.load 14 0)) <| .seq (.op (.load 12 1)) <|
  .seq (.op (.alu .wordMul 2 ![14,12])) <| .seq (.op (.alu .wordAdd 6 ![5,12])) <|
  .seq (.op (.copy 4 6)) <| .seq (.op (.alu .wordAdd 15 ![6,2]))
    (.op (.alu .toField 16 ![1]))

private structure Ready (s : D) (k n : ℕ) : Prop extends Bounds s (k*n) where
  rhs : s.regs 5 = .inl 2
  start : s.regs 6 = .inl (base n)
  cols : s.regs 12 = .inl n
  rows : s.regs 14 = .inl k
  out : s.regs 15 = .inl (offset k n)

private theorem locate_spec (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (front k v)) (room : extent k n < 2^w) :
    ∃ t, Exec w locate s t 9 ∧ Ready t k n ∧ t.regs 4 = .inl (base n) ∧
      t.regs 16 = .inr 1 ∧ Holds t 2 v ∧ t.mem = s.mem := by
  rw [front,outputsSlice_cons,vector_slice] at data
  obtain ⟨row,col,rhs⟩ := data
  unfold extent offset base at room
  have lk : k < 2^w := by omega
  have ln : n < 2^w := by omega
  refine ⟨_,thenDo 8 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 7 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 6 (exec_read (a := 0) (v := .inl k) (by exact zero) (by exact row) (by omega)
      (decide_eq_true lk)) <|
    thenDo 5 (exec_read (a := 1) (v := .inl n) rfl (by exact col) (by omega) (decide_eq_true ln)) <|
    thenDo 4 (exec_wordMul rfl rfl lk ln (by omega)) <|
    thenDo 3 (exec_wordAdd (u := 2) (v := n) rfl rfl (by omega)) <|
    thenDo 2 (exec_copy (n := 2+n) rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := 2+n) (v := k*n) rfl rfl (by omega))
      (exec_toField (i := 1) rfl (by omega)),⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,rhs,rfl⟩
  change Sum.inr (α := ℕ) ((1:ℕ):ℝ) = .inr 1
  simp

private def header : Block :=
  .seq (.op (.copy 4 15)) <| .seq (Dense.putWord 14) (.op (.copy 13 4))

private theorem header_spec (h : Ready s k n) (room : extent k n < 2^w) :
    ∃ t, Exec w header s t 4 ∧ Writes w header s (offset k n) 1 ∧
      Dense.RowArgs t (base n) 2 (offset k n+1) k n ∧ t.regs 15 = .inl (offset k n) ∧
      t.mem (offset k n) = .inl k ∧ ∀ j < offset k n, t.mem j = s.mem j := by
  unfold extent at room
  let p := offset k n
  have cap : p < 2^w := by unfold p; omega
  let d := s.set 4 (.inl p)
  have cp := exec_copy (dst := 4) h.out cap
  have put := Dense.put_spec (s := d) (src := 14) (v := k) (p := p)
    rfl h.one h.rows (by omega) (by unfold p; omega : p+1 < 2^w)
  refine ⟨_,cp.seq <| put.seq <| exec_copy (n := p+1) rfl (by unfold p; omega),?_,
    ⟨⟨h.one,h.len⟩,rfl,h.rhs,h.start,h.cols,rfl,h.rows⟩,h.out,?_,?_⟩
  · unfold header
    refine AtOps.seq cp.within (WritesIn.read rfl) <| AtOps.seq put.within ?_ (WritesIn.read rfl)
    rw [Dense.putWord, AtOps]
    refine ⟨WritesIn.store (a := p) ?_ (by exact ⟨le_rfl,Nat.lt_succ_self _⟩),
      fun _ _ _ => WritesIn.read rfl⟩
    change address (K := ℝ) w (.inl p) = some p
    simp [address,cap]
  · simp [Data.set,Data.write,p]
  · intro j hj
    simp [Data.set,Data.write,p,d,ne_of_lt hj]

def program : Block :=
  .seq locate <| .seq convertSigns <| .seq header (zeroScatter Dense.contribution)

def consumerTime (k n : ℕ) := 24*k*n + 4*k + 24

theorem program_spec (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (front k v))
    (bit : BitsAt s (base n) ω) (room : extent k n < 2^w) :
    ∃ t, Exec w program s t (24*k*n+4*k+23) ∧
      WritesIn w program s (Set.Ico (base n) (extent k n)) ∧
      slice 15 vectorEnc w (List.ofFn (project ω v)) t ∧
      Holds t (base n) (Dense.flat (matrix ω)) ∧ Holds t 2 v := by
  obtain ⟨a,init,ready,start,unit,rhs,mem⟩ := locate_spec zero data room
  have cap : offset k n < 2^w := by unfold extent at room; omega
  have wide : 1 < 2^w := by unfold offset base at cap; omega
  obtain ⟨b,convert,writes,signs,keep,rest⟩ := convertSigns_spec ready.toBounds start unit
    (show BitsAt a (base n) ω from fun i j => (congrFun mem _).trans (bit i j)) wide cap
  have ptr : Ready b k n := ⟨⟨(keep _ (by decide)).trans ready.one,
    (keep _ (by decide)).trans ready.len⟩,(keep _ (by decide)).trans ready.rhs,
    (keep _ (by decide)).trans ready.start,(keep _ (by decide)).trans ready.cols,
    (keep _ (by decide)).trans ready.rows,(keep _ (by decide)).trans ready.out⟩
  obtain ⟨c,set,head,args,ret,len,before⟩ := header_spec ptr room
  have vec : Holds c 2 v := fun i =>
    (before _ (by unfold offset base; omega)).trans
      ((rest _ (.inl (by unfold base; omega))).trans (rhs i))
  have mat : Holds c (base n) (Dense.flat (matrix ω)) := fun i =>
    (before _ (by unfold offset; omega)).trans (signs i)
  obtain ⟨t,mul,changed,out,_,frame⟩ := Dense.apply_spec args mat vec
    (by unfold offset; omega) (by unfold offset base; omega) room
  rw [matrix_apply] at out
  refine ⟨t,?_,?_,vectorResult ((frame.reg 15 (by decide)).trans ret)
    (by unfold extent at room; omega) ((frame.mem _ (by simp)).trans len) out,?_,?_⟩
  · rw [show 24*k*n+4*k+23 = 9+(1+(k*n*10+2)+(4+(4*k+k*n*14+7))) by ring]
    exact init.seq (convert.seq (set.seq mul))
  · refine AtOps.seq init.within (WritesIn.read (by decide)) <|
      AtOps.seq convert.within (WritesIn.mono writes ?_) <|
        AtOps.seq set.within (WritesIn.mono head ?_) (WritesIn.mono changed ?_)
    all_goals intro j hj; simp only [Set.mem_Ico,extent,offset] at *; omega
  · intro i
    exact (frame.mem _ (by simp only [Set.mem_Ico,offset]; omega)).trans (mat i)
  intro i
  exact (frame.mem _ (by simp only [Set.mem_Ico,offset,base]; omega)).trans (vec i)

def width (k n : ℕ) := Cslib.WordRAM.logWidth 8 (extent k n)

def client (k : ℕ) (v : Vec n) : Words.Client 24 where
  front := front k v
  program := program.program 15
  fuel := consumerTime k n
  base := base n
  count := k*n
  bits := 1

theorem input_fits (v : Vec n) (hw : width k n ≤ w) :
    InputFits w (front k v) := by
  have le := (space_of_width hw).2
  unfold extent offset base at le
  refine ⟨by rw [front_length,base]; omega,?_⟩
  intro x hx
  rw [front,vector_cells] at hx
  simp only [List.mem_cons,List.mem_ofFn] at hx
  rcases hx with rfl|rfl|⟨i,rfl⟩
  · exact decide_eq_true (by omega : k < 2^w)
  · exact decide_eq_true (by omega : n < 2^w)
  rfl

theorem generated (v : Vec n) (hw : width k n ≤ w) {t : Words.State}
    (written : Words.Written (base n) (k*n) 1 (Words.start (base n) (k*n) 1) t) :
    let c := client k v
    let σ := signLayout k n (Words.words (base n) (k*n) 1 t)
    WritesIn w program (c.entry t).data (Set.Ico (base n) (extent k n)) ∧
    ExecutesSlice w c.program (c.entry t) (vectorEnc.encode (List.ofFn (project σ v))) c.fuel := by
  obtain ⟨wide,cap⟩ := space_of_width hw
  have pc : program.size < 2^8 := by decide
  have room : extent k n < 2^w := by omega
  obtain ⟨d,run,writes,out,_,_⟩ := program_spec
    (s := Words.shared (front k v) t) rfl (Words.front_slice _ _)
    (sign_at (front_length k v).le written) room
  exact ⟨writes,out.halt run (pc.trans_le (Nat.pow_le_pow_right (by decide) wide))⟩

variable {ε δ : ℝ}

/-- One bit per coefficient. This cost includes both halts, conversion of
the table and returning the unnormalized projected vector. -/
theorem project_random (v : Vec n) (he : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ)
    (hk : rows 1 ε δ ≤ k) (hw : width k n ≤ w) :
    InputFits w (front k v) ∧
    (client k v).Guarantee .word w (30*k*n+4*k+27) (k*n) δ
      (fun out => ∃ y : Vec k, out = vectorEnc.encode (List.ofFn y) ∧
        |energy y/k - energy v| ≤ ε*energy v) := by
  have cap := (space_of_width hw).2
  unfold extent offset at cap
  have law := project_family (fun _ : Unit => v) he small hd
    (show rows (Fintype.card Unit) ε δ ≤ k by simpa using hk)
  let ok (σ : Fin k → Fin n → Bool) := |energy (project σ v)/k - energy v| ≤ ε*energy v
  have risk : SC.risk ok ≤ δ := by
    exact (SC.risk_mono (fun σ h => h ())).trans law
  refine ⟨input_fits v hw, Words.Client.verify _ _
    (by change base n+k*n < 2^w; omega)
    (by change 2^1 < 2^w; unfold base at cap; omega)
    (by change 6*(k*n)+3+consumerTime k n ≤ _; unfold consumerTime; apply le_of_eq; ring)
    (by change 1*(k*n) ≤ k*n; simp)
    (fun x => ok (signLayout k n x)) ?_ ?_⟩
  · exact (Random.mean_equiv (signLayout k n) (fun _ => rfl)).trans_le risk
  intro t written yes
  exact ⟨_,_,(generated v hw written).2,le_rfl,_,rfl,yes⟩

end JL
end MatrixAlgorithms
