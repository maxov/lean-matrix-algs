import Algorithms.Matrix.Freivalds.Loop

/-! Ordinary square matrices and a supplied tape. No acceptance test or
word-to-field conversion is part of the input encoding. -/
namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open scoped Matrix

variable {n p q u w : ℕ} {s t : D} {A B C : Dense.Mat n n} {l : List Bool}

structure Input where
  n : ℕ
  k : ℕ
  A : Dense.Mat n n
  B : Dense.Mat n n
  C : Dense.Mat n n
  tape : List Bool
  enough : k*n ≤ tape.length

def enc : ValueEncoding real Input :=
  let mat := encList vectorEnc
  (encProd encWord (encProd encWord (encProd mat (encProd mat (encProd mat (encList encBool)))))).comap
    (fun x => (x.n,x.k,Dense.rows x.A,Dense.rows x.B,Dense.rows x.C,x.tape)) (by
      rintro ⟨n,k,A,B,C,l,h⟩ ⟨m,j,D,E,F,r,g⟩ eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,a,b,c,rfl⟩ := eq
      have inj {X Y : Dense.Mat n n} (e : Dense.rows X = Dense.rows Y) : X = Y :=
        Operator.rows.inj (congrArg (encList vectorEnc).encode e)
      rw [inj a,inj b,inj c])

def verify (x : Input) := accepts x.A x.B x.C x.k x.tape
def used (x : Input) := rounds x.A x.B x.C x.k x.tape
def base (x : Input) := firstBit x.n + x.tape.length
def volume (x : Input) := x.n*x.n + x.n + x.k + x.tape.length + 1

def ready : Rep real 24 Input := fun w x s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (enc.encode x) ∧
    x.k < 2^w ∧ base x+x.n+x.n+x.n < 2^w

variable {x : Input}

theorem init (hw : Cslib.WordRAM.logWidth 8 (volume x) ≤ w) :
    ready w x (initial (enc.encode x)) := by
  have fit := (space_of_width hw).2
  unfold volume at fit
  refine ⟨rfl,initial_slice _,by omega,?_⟩
  unfold base firstBit third second stride
  rw [Nat.mul_add, mul_one]
  omega

theorem unpack (data : OutputsSlice s.mem 0 (enc.encode x)) :
    s.mem 0 = .inl x.n ∧ s.mem 1 = .inl x.k ∧
    OutputsSlice s.mem 2 (rows.cells x.A) ∧
    OutputsSlice s.mem (second x.n) (rows.cells x.B) ∧
    OutputsSlice s.mem (third x.n) (rows.cells x.C) ∧
    s.mem (third x.n+stride x.n) = .inl x.tape.length ∧
    Bits s (firstBit x.n) x.tape := by
  change OutputsSlice s.mem 0 (.inl x.n :: .inl x.k :: (rows.cells x.A ++
    (rows.cells x.B ++ (rows.cells x.C ++ (encList encBool : ValueEncoding real
      (List Bool)).encode x.tape)))) at data
  rw [outputsSlice_cons,outputsSlice_cons] at data
  obtain ⟨size,count,mem⟩ := data
  obtain ⟨a,mem⟩ := MatrixAlgorithms.split mem
  rw [cells_length] at mem
  obtain ⟨b,mem⟩ := MatrixAlgorithms.split mem
  rw [cells_length] at mem
  obtain ⟨c,mem⟩ := MatrixAlgorithms.split mem
  rw [cells_length,encList_encode,outputsSlice_cons] at mem
  refine ⟨size,count,a,b,c,mem.1,?_⟩
  have words := mem.2
  have encB : (encBool (K := ℝ) (less := fun a b => some (decide (a < b)))).encode =
      (fun b => [.inl b.toNat]) := funext encBool_encode
  rw [encB,← List.map_eq_flatMap] at words
  intro i hi
  have e := words i (by simp [hi])
  rw [List.getElem_map] at e
  exact e

def setup : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 14 0)) <|
  .seq (.op (.load 22 1)) <| .seq (.op (.const 17 (.word 2))) <|
  .seq (.op (.alu .wordAdd 4 ![14,1])) <| .seq (.op (.alu .wordMul 4 ![14,4])) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) <| .seq (.op (.alu .wordAdd 16 ![17,4])) <|
  .seq (.op (.alu .wordAdd 15 ![16,4])) <| .seq (.op (.alu .wordAdd 21 ![15,4])) <|
  .seq (.op (.load 18 21)) <| .seq (.op (.alu .wordAdd 21 ![21,1])) <|
  .seq (.op (.alu .wordAdd 18 ![21,18])) <| .seq (.op (.alu .wordAdd 19 ![18,14])) <|
  .seq (.op (.alu .wordAdd 20 ![19,14])) (.op (.const 23 (.word 1)))

theorem setup_spec (h : ready w x s) :
    ∃ d, Exec w setup s d 16 ∧ Fixed d x.A x.B x.C (base x) ∧
      d.regs 21 = .inl (firstBit x.n) ∧ d.regs 22 = .inl x.k ∧ d.regs 23 = .inl 1 ∧
      Bits d (firstBit x.n) x.tape ∧ d.mem = s.mem := by
  obtain ⟨zero,data,fk,room⟩ := h
  obtain ⟨hn,hk,a,b,c,len,tape⟩ := unpack data
  have sep : firstBit x.n ≤ base x := Nat.le_add_right _ _
  have cap : firstBit x.n < 2^w := by omega
  have fn : x.n < 2^w := by omega
  have fl : x.tape.length < 2^w := by unfold base at room; omega
  have lim := cap
  unfold firstBit third second stride at lim
  have one : 1 < 2^w := by omega
  have sizes : stride x.n < 2^w ∧ second x.n < 2^w ∧ third x.n < 2^w ∧
      third x.n + stride x.n < 2^w := by unfold third second stride; omega
  refine ⟨_,thenDo 15 (exec_word one) <|
    thenDo 14 (exec_read (a := 0) (by exact zero) hn (Nat.two_pow_pos _) (decide_eq_true fn)) <|
    thenDo 13 (exec_read (a := 1) rfl hk one (decide_eq_true fk)) <|
    thenDo 12 (exec_word (by omega)) <|
    thenDo 11 (exec_wordAdd (u := x.n) (v := 1) rfl rfl (by omega)) <|
    thenDo 10 (exec_wordMul (i := x.n) (j := x.n+1) rfl rfl fn (by omega) (by omega)) <|
    thenDo 9 (exec_wordAdd (u := x.n*(x.n+1)) (v := 1) rfl rfl sizes.1) <|
    thenDo 8 (exec_wordAdd (u := 2) (v := stride x.n) rfl rfl sizes.2.1) <|
    thenDo 7 (exec_wordAdd (u := second x.n) (v := stride x.n) rfl rfl sizes.2.2.1) <|
    thenDo 6 (exec_wordAdd (u := third x.n) (v := stride x.n) rfl rfl sizes.2.2.2) <|
    thenDo 5 (exec_read (a := third x.n+stride x.n) rfl len sizes.2.2.2 (decide_eq_true fl)) <|
    thenDo 4 (exec_wordAdd (u := third x.n+stride x.n) (v := 1) rfl rfl cap) <|
    thenDo 3 (exec_wordAdd (u := firstBit x.n) (v := x.tape.length) rfl rfl
      (show base x < 2^w by omega)) <|
    thenDo 2 (exec_wordAdd (u := base x) (v := x.n) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := base x+x.n) (v := x.n) rfl rfl (by omega)) <|
    exec_word one,⟨⟨zero,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,a,b,c,sep⟩,rfl,rfl,rfl,tape,rfl⟩

end
end MatrixAlgorithms.Freivalds
