import MatrixAlgorithms.OperatorService
import MatrixAlgorithms.Flat

/-! Two vectors and a length-prefixed operator. The outer length lets
the caller locate the next argument without scanning the operator. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

abbrev Shape := ℕ → ℕ → Type

/-- Additional scratch for an independent temporary vector. -/
def extra (reuse : Bool) (m : ℕ) := if reuse then 0 else m

/-- Only the persistent representation is needed to locate arguments.
It can be shared by operators with different workspace requirements. -/
structure Storage (F : Shape) where
  cells : ∀ {m n}, F m n → Cells
  inj : ∀ {m n}, Function.Injective (@cells m n)

/-- Bundle the uniform code and its per-datum proofs. The concrete data
types and both dimensions are independent of this bundle. -/
structure Family (F : Shape) extends Storage F where
  action : ∀ {m n}, F m n → Vec n →ₗ[ℝ] Vec m
  cost : ∀ {m n}, F m n → Vec n → ℕ
  code : Block
  correct : ∀ {m n} (a : F m n), Implements code (cells a) (action a) (cost a)

instance {F : Shape} : Coe (Family F) (Storage F) := ⟨Family.toStorage⟩

def rows : Family Dense.Mat where
  cells A := (encList vectorEnc).encode (Dense.rows A)
  inj := by
    intro m n A B eq
    have h := List.ofFn_injective ((encList vectorEnc).injective eq)
    exact Matrix.ext fun i j => congrFun (List.ofFn_injective (congrFun h i)) j
  action A := A.mulVecLin
  cost {m n} _ _ := m*(9*n+11)+7
  code := dense
  correct := dense_spec

abbrev Entries (m n : ℕ) := Σ z, COO m n z

def triples : Family Entries where
  cells a := COO.triplesEnc.encode a.2.triples
  inj := by
    rintro m n ⟨z,A⟩ ⟨l,B⟩ eq
    have h := COO.triplesEnc.injective eq
    have same : z = l := by simpa [COO.triples] using congrArg (fun t => t.2.2.length) h
    subst l
    dsimp only at h
    rw [COO.triples_injective h]
  action a := a.2.matrix.mulVecLin
  cost {m _} a _ := 4*m+16*a.1+15
  code := sparse
  correct a := sparse_spec a.2

structure Request (F : Shape) where
  m : ℕ
  n : ℕ
  a : F m n
  x : Vec n
  y : Vec m

variable {F : Shape} (op : Storage F)

def cellsEnc : ValueEncoding real Cells :=
  encList (.ofFixedLength (fun v => [v]) 1 (fun _ => rfl) (by intro a b h; simpa using h))

theorem cells_encode (l : Cells) : cellsEnc.encode l = .inl l.length :: l := by
  change .inl l.length :: l.flatMap (fun v => [v]) = _
  simp

def requestEnc : ValueEncoding real (Request F) :=
  (encProd vectorEnc (encProd vectorEnc cellsEnc)).comap
    (fun z => (List.ofFn z.x,List.ofFn z.y,op.cells z.a)) (by
      rintro ⟨m,n,a,x,y⟩ ⟨r,c,b,u,v⟩ eq
      obtain ⟨hx,hy,ha⟩ := (Prod.mk.inj eq).imp_right Prod.mk.inj
      have hn : n = c := by simpa using congrArg List.length hx
      have hm : m = r := by simpa using congrArg List.length hy
      subst c r
      dsimp only at hx hy ha
      rw [List.ofFn_injective hx,List.ofFn_injective hy,op.inj ha])

namespace Request
variable (z : Request F)

def right := z.n+1+1
def base := z.right+z.m+1
def limit := z.base + (op.cells z.a).length

theorem length : ((requestEnc op).encode z).length = z.limit op := by
  change (vectorEnc.encode (List.ofFn z.x) ++ (vectorEnc.encode (List.ofFn z.y) ++
    cellsEnc.encode (op.cells z.a))).length = _
  rw [List.length_append, List.length_append, vector_length, vector_length,
    cells_encode, List.length_cons]
  unfold limit base right
  omega

structure Stored (s : D) : Prop where
  cols : s.mem 0 = .inl z.n
  rows : s.mem (z.n+1) = .inl z.m
  len : s.mem (z.right+z.m) = .inl (op.cells z.a).length
  x : Holds s 1 z.x
  y : Holds s z.right z.y
  data : OutputsSlice s.mem z.base (op.cells z.a)

theorem unpack {s : D} (h : OutputsSlice s.mem 0 ((requestEnc op).encode z)) :
    z.Stored op s := by
  obtain ⟨x,r⟩ := MatrixAlgorithms.split (l := vectorEnc.encode (List.ofFn z.x))
    (r := vectorEnc.encode (List.ofFn z.y) ++ cellsEnc.encode (op.cells z.a)) h
  rw [zero_add,vector_length] at r
  obtain ⟨y,d⟩ := MatrixAlgorithms.split r
  rw [vector_length,show z.n+1+(z.m+1) = z.right+z.m by unfold right; omega,
    cells_encode,outputsSlice_cons] at d
  exact ⟨(vector_slice.mp x).1,(vector_slice.mp y).1,d.1,(vector_slice.mp x).2,
    (vector_slice.mp y).2,d.2⟩

end Request

def locate : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 16 0)) <|
  .seq (.op (.alu .wordAdd 20 ![16,1])) <| .seq (.op (.load 14 20)) <|
  .seq (.op (.alu .wordAdd 20 ![20,1])) <| .seq (.op (.alu .wordAdd 18 ![20,14])) <|
  .seq (.op (.load 19 18)) <| .seq (.op (.alu .wordAdd 18 ![18,1]))
    (.op (.alu .wordAdd 19 ![18,19]))

structure Located (z : Request F) (s : D) : Prop extends Header s z.m where
  cols : s.regs 16 = .inl z.n
  rhs : s.regs 20 = .inl z.right
  matrix : s.regs 18 = .inl z.base
  next : s.regs 19 = .inl (z.limit op)

theorem locate_spec {w : ℕ} {z : Request F} {s : D} (zero : s.regs 0 = .inl 0)
    (data : z.Stored op s) (room : z.limit op < 2^w) :
    ∃ d, Exec w locate s d 9 ∧ Located op z d ∧ d.mem = s.mem := by
  have eq : z.limit op = z.base+(op.cells z.a).length := rfl
  have ep : z.base = z.right+z.m+1 := rfl
  have er : z.right = z.n+1+1 := rfl
  unfold locate
  refine ⟨_, thenDo 8 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 7 (exec_read (a := 0) (v := .inl z.n) (by exact zero) data.cols (by omega)
      (decide_eq_true (show z.n < 2^w by omega))) <|
    thenDo 6 (exec_wordAdd (u := z.n) (v := 1) rfl rfl (by omega)) <|
    thenDo 5 (exec_read (a := z.n+1) (v := .inl z.m) rfl data.rows (by omega)
      (decide_eq_true (show z.m < 2^w by omega))) <|
    thenDo 4 (exec_wordAdd (u := z.n+1) (v := 1) rfl rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := z.right) (v := z.m) rfl rfl (by omega)) <|
    thenDo 2 (exec_read (a := z.right+z.m) (v := .inl (op.cells z.a).length) rfl data.len
      (by omega) (decide_eq_true (show (op.cells z.a).length < 2^w by omega))) <|
    thenDo 1 (exec_wordAdd (u := z.right+z.m) (v := 1) rfl rfl (by omega))
      (exec_wordAdd (u := z.base) (v := (op.cells z.a).length) rfl rfl room),
    ⟨⟨zero,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩

end
end MatrixAlgorithms.Operator
