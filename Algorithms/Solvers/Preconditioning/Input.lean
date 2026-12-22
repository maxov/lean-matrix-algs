import Algorithms.Matrix.Operator.Input
import Algorithms.Solvers.Richardson.Theory

/-! A Richardson problem is two independent square operators, two
vectors and a runtime rate and count. The first vector is the iterate.
The operator slices may have unrelated lengths and encodings. -/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
noncomputable section

structure Input (F G : Shape) where
  n : ℕ
  a : F n n
  d : G n n
  x : Vec n
  b : Vec n
  rate : ℝ
  k : ℕ

variable {F G : Shape} (A : Storage F) (B : Storage G) (reuse : Bool)

def request (z : Input F G) : Request F := ⟨z.n,z.n,z.a,z.x,z.b⟩

def enc : ValueEncoding real (Input F G) :=
  (encProd (requestEnc A) (encProd encReal (encProd encWord cellsEnc))).comap
    (fun z => (request z,z.rate,z.k,B.cells z.d)) (by
      rintro ⟨n,a,d,x,b,c,k⟩ ⟨m,e,g,y,f,l,j⟩ h
      simp only [request,Prod.mk.injEq,Request.mk.injEq] at h
      obtain ⟨⟨rfl,_,ha,hx,hb⟩,rfl,rfl,hd⟩ := h
      rw [eq_of_heq ha,eq_of_heq hx,eq_of_heq hb,B.inj hd])

variable (z : Input F G)

def tail := (request z).limit A
def pre := tail A z + 3
def extent := pre A z + (B.cells z.d).length
def image := extent A B z + 1
def residual := image A B z + extra reuse z.n
def correction := residual A B reuse z + z.n

theorem layout : (enc A B).encode z =
    (requestEnc A).encode (request z) ++
      (.inr z.rate :: .inl z.k :: .inl (B.cells z.d).length :: B.cells z.d) := by
  change _ ++ (encReal.encode z.rate ++ (encWord.encode z.k ++ cellsEnc.encode (B.cells z.d))) = _
  rw [cells_encode]
  rfl

theorem length : ((enc A B).encode z).length = extent A B z := by
  rw [layout,List.length_append,Request.length,List.length_cons,List.length_cons,List.length_cons]
  unfold extent pre tail
  omega

theorem offsets :
    1+z.n ≤ (request z).right ∧ (request z).right+z.n < (request z).base ∧
    (request z).base+(A.cells z.a).length < pre A z ∧
    pre A z+(B.cells z.d).length < image A B z ∧
    (image A B z = residual A B reuse z ∨ image A B z+z.n = residual A B reuse z) ∧
    residual A B reuse z+z.n = correction A B reuse z := by
  unfold correction residual image extent pre tail Request.limit Request.base Request.right request extra
  dsimp
  split <;> omega

/-- A caller may keep the iterate before or after the input arrays.
Registers 21 and 22 may name the same buffer for the image and residual. -/
structure Buffers where
  out : ℕ
  rhs : ℕ
  mat : ℕ
  aux : ℕ
  image : ℕ
  residual : ℕ
  correction : ℕ
  curReg : Reg
  imgReg : Reg

def standard : Buffers :=
  ⟨0,(request z).right,(request z).base,pre A z,image A B z,residual A B reuse z,
    correction A B reuse z,1,21⟩

variable (buf : Buffers)

def Separated : Prop :=
  buf.out+1+z.n ≤ buf.image ∧ buf.rhs+z.n ≤ buf.image ∧
  buf.mat+(A.cells z.a).length < buf.image ∧ buf.aux+(B.cells z.d).length < buf.image ∧
  (buf.rhs+z.n ≤ buf.out ∨ buf.out+1+z.n ≤ buf.rhs) ∧
  (buf.mat+(A.cells z.a).length ≤ buf.out ∨ buf.out+1+z.n ≤ buf.mat) ∧
  (buf.aux+(B.cells z.d).length ≤ buf.out ∨ buf.out+1+z.n ≤ buf.aux) ∧
  (buf.image = buf.residual ∨ buf.image+z.n = buf.residual) ∧
  buf.residual+z.n = buf.correction

theorem standard_separated : Separated A B z (standard A B reuse z) := by
  have := offsets A B reuse z
  simp only [Separated,standard]
  omega

/-- For a prepared query keep the result and both scratch vectors
after the persistent data. The image becomes the residual in place. -/
def trailing (n mat aux rhs out : ℕ) : Buffers :=
  ⟨out,rhs,mat,aux,out+1+n,out+1+n,out+1+n+n,21,22⟩

theorem trailing_separated {mat aux rhs out : ℕ} (ha : mat+(A.cells z.a).length ≤ out)
    (hb : aux+(B.cells z.d).length ≤ out) (hr : rhs+z.n ≤ out) :
    Separated A B z (trailing z.n mat aux rhs out) := by
  simp [Separated,trailing,ha,hb,hr]
  omega

structure Registers (i : ℕ) (s : D) : Prop extends Header s z.n where
  rate : s.regs 15 = .inr z.rate
  count : s.regs 16 = .inl z.k
  idx : s.regs 17 = .inl i
  mat : s.regs 18 = .inl buf.mat
  precond : s.regs 19 = .inl buf.aux
  rhs : s.regs 20 = .inl buf.rhs
  cur : s.regs buf.curReg = .inl (buf.out+1)
  img : s.regs buf.imgReg = .inl buf.image
  res : s.regs 22 = .inl buf.residual
  corr : s.regs 23 = .inl buf.correction

structure Fixed (w i : ℕ) (s : D) : Prop extends Registers z buf i s where
  len : s.mem buf.out = .inl z.n
  right : Holds s buf.rhs z.b
  data : OutputsSlice s.mem buf.mat (A.cells z.a)
  aux : OutputsSlice s.mem buf.aux (B.cells z.d)
  room : buf.correction + z.n < 2^w
  fits : z.k < 2^w
  sep : Separated A B z buf
  saveCur : Live buf.curReg ∧ buf.curReg ≠ 17
  saveImg : Live buf.imgReg ∧ buf.imgReg ≠ 17

def live (i : ℕ) : Rep real 24 (Vec z.n) := fun w x s =>
  Fixed A B z buf w i s ∧ Holds s (buf.out+1) x

def setup (reuse : Bool) : Block :=
  .seq locate <| .seq (.op (.load 15 19)) <| .seq (.op (.alu .wordAdd 19 ![19,1])) <|
  .seq (.op (.load 16 19)) <| .seq (.op (.alu .wordAdd 19 ![19,1])) <|
  .seq (.op (.load 21 19)) <| .seq (.op (.alu .wordAdd 19 ![19,1])) <|
  .seq (.op (.alu .wordAdd 21 ![19,21])) <| .seq (.op (.alu .wordAdd 21 ![21,1])) <|
  .seq (.op (.alu .wordAdd 22 ![21,if reuse then 0 else 14])) <|
  .seq (.op (.alu .wordAdd 23 ![22,14])) (.op (.const 17 (.word 0)))

theorem setup_spec {s : D} {w : ℕ} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((enc A B).encode z))
    (room : correction A B reuse z + z.n < 2^w) (fits : z.k < 2^w) :
    ∃ d, Exec w (setup reuse) s d 20 ∧ live A B z (standard A B reuse z) 0 w z.x d ∧ d.mem = s.mem := by
  rw [layout] at stored
  obtain ⟨l,r⟩ := MatrixAlgorithms.split stored
  rw [zero_add,Request.length,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at r
  have data := (request z).unpack A l
  have ep : pre A z = tail A z+3 := rfl
  have ee : extent A B z = pre A z+(B.cells z.d).length := rfl
  have ei : image A B z = extent A B z+1 := rfl
  have er : residual A B reuse z = image A B z+extra reuse z.n := rfl
  have ec : correction A B reuse z = residual A B reuse z+z.n := rfl
  obtain ⟨d,start,ptr,mem⟩ := locate_spec A zero data (by change tail A z < 2^w; omega)
  unfold setup
  refine ⟨_,thenDo 11 start <|
    thenDo 10 (exec_read (a := tail A z) (v := .inr z.rate) ptr.next
      ((congrFun mem _).trans r.1) (by omega) rfl) <|
    thenDo 9 (exec_wordAdd (u := tail A z) (v := 1) (by exact ptr.next) (by exact ptr.one)
      (by omega)) <|
    thenDo 8 (exec_read (a := tail A z+1) (v := .inl z.k) rfl
      ((congrFun mem _).trans r.2.1) (by omega) (decide_eq_true fits)) <|
    thenDo 7 (exec_wordAdd (u := tail A z+1) (v := 1) rfl (by exact ptr.one) (by omega)) <|
    thenDo 6 (exec_read (a := tail A z+2) (v := .inl (B.cells z.d).length) rfl
      ((congrFun mem _).trans r.2.2.1) (by omega)
      (decide_eq_true (show (B.cells z.d).length < 2^w by omega))) <|
    thenDo 5 (exec_wordAdd (u := tail A z+2) (v := 1) rfl (by exact ptr.one) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := pre A z) (v := (B.cells z.d).length) rfl rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := extent A B z) (v := 1) rfl (by exact ptr.one) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := image A B z) (v := extra reuse z.n) rfl ?_ (by omega)) <|
    thenDo 1 (exec_wordAdd (u := residual A B reuse z) (v := z.n) rfl (by exact ptr.rows) (by omega))
      (exec_word (Nat.two_pow_pos w)),
    ⟨⟨⟨⟨ptr.zero,ptr.one,ptr.rows⟩,rfl,rfl,rfl,ptr.matrix,rfl,ptr.rhs,ptr.one,rfl,rfl,rfl⟩,
      (congrFun mem _).trans data.cols,fun i => (congrFun mem _).trans (data.y i),
      fun i hi => (congrFun mem _).trans (data.data i hi),
      fun i hi => (congrFun mem _).trans (r.2.2.2 i hi),room,fits,
      standard_separated A B reuse z,by change Live 1 ∧ (1 : Reg) ≠ 17; decide,
      by change Live 21 ∧ (21 : Reg) ≠ 17; decide⟩,
      fun i => (congrFun mem _).trans (data.x i)⟩,mem⟩
  cases reuse
  · exact ptr.rows
  · exact ptr.zero

end
end MatrixAlgorithms.Preconditioned
