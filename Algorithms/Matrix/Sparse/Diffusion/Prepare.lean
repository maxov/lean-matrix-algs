import Algorithms.Matrix.Sparse.Diffusion.Source

/-! Open the shipment arrays and double the input masses in place.
The caller supplies the vertex count, output address and input bases. -/
noncomputable section
namespace MatrixAlgorithms.COO.Diffusion
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n z q a p b : ℕ} {s t : D} {A : COO n n z} {d : Vec n}

def locate : Block :=
  .seq (.op (.load 12 22)) <| .seq (.op (.copy 14 2)) <|
  .seq (.op (.alu .wordAdd 15 ![22,1])) <| .seq (.op (.alu .wordAdd 16 ![15,12])) <|
  .seq (.op (.alu .wordAdd 16 ![16,1])) <| .seq (.op (.alu .wordAdd 17 ![16,12])) <|
  .seq (.op (.alu .wordAdd 17 ![17,1])) <| .seq (.op (.alu .wordAdd 19 ![12,12])) <|
  .seq (.op (.alu .wordAdd 19 ![19,14])) (.op (.copy 4 6))

theorem locate_spec (head : Bounds s n) (zero : s.regs 0 = .inl 0)
    (mass : s.regs 18 = .inl q) (out : s.regs 6 = .inl p) (base : s.regs 22 = .inl a)
    (lo : q+n ≤ p) (hi : p+3*(z+z+n)+3 ≤ a) (room : a+height z < 2^w)
    (mat : OutputsSlice s.mem a (triplesEnc.encode A.triples)) (vec : Holds s q d) :
    ∃ t, Exec w locate s t 10 ∧ Source w q a A d t ∧ t.regs 4 = .inl p ∧ t.mem = s.mem := by
  obtain ⟨num,arr⟩ := unpack_arrays mat
  have c : a+1+z+1 = a+columns z := by unfold columns; omega
  have v : a+1+z+1+z+1 = a+weights z := by unfold weights columns; omega
  have last : a+1+z+1+z+1+z = a+height z := by unfold height weights columns; omega
  unfold locate
  refine ⟨_,thenDo 9 (exec_read base num (by omega) (decide_eq_true (by omega : z < 2^w))) <|
    thenDo 8 (exec_copy (n := n) (by exact head.len) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := a) (v := 1) (by exact base) (by exact head.one) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := a+1) (v := z) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordAdd (u := a+1+z) (v := 1) rfl (by exact head.one) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := a+1+z+1) (v := z) rfl rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := a+1+z+1+z) (v := 1) rfl (by exact head.one) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := z) (v := z) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := z+z) (v := n) rfl rfl (by omega))
      (exec_copy (n := p) (by exact out) (by omega)),?_,rfl,rfl⟩
  exact ⟨room,by omega,by omega,zero,head.one,rfl,rfl,rfl,congrArg Sum.inl c,
    congrArg Sum.inl v,mass,rfl,base,⟨arr.row,arr.col,arr.weight⟩,vec⟩

def prepare : Block :=
  .seq (.op (.copy 4 18)) <| .seq (.op (.copy 5 18)) (.seq Kernel.add locate)

theorem prepare_spec (head : Bounds s n) (zero : s.regs 0 = .inl 0)
    (mass : s.regs 18 = .inl q) (out : s.regs 6 = .inl p) (base : s.regs 22 = .inl a)
    (lo : q+n ≤ p) (hi : p+3*(z+z+n)+3 ≤ a) (room : a+height z < 2^w)
    (mat : OutputsSlice s.mem a (triplesEnc.encode A.triples)) (vec : Holds s q d) :
    ∃ t, Exec w prepare s t (10*n+15) ∧ Source w q a A (d+d) t ∧ t.regs 4 = .inl p ∧
      Outside s t q n := by
  have start := exec_copy (dst := 4) mass (by omega : q < 2^w)
  have next := exec_copy (s := s.set 4 (.inl q)) (a := 18) (dst := 5) (n := q)
    mass (by omega : q < 2^w)
  let u := (s.set 4 (.inl q)).set 5 (.inl q)
  obtain ⟨v,go,_,dbl,keep,fr⟩ := add_spec (s := u) (w := w) (p := q) (q := q)
    ⟨head.one,head.len⟩ rfl rfl (by omega) (by omega) (by omega) (by omega) vec vec
  obtain ⟨t,last,ready,addr,rest⟩ := locate_spec (A := A)
    ⟨(keep 1 (by decide)).trans head.one,(keep 2 (by decide)).trans head.len⟩
    ((keep 0 (by decide)).trans zero) ((keep 18 (by decide)).trans mass)
    ((keep 6 (by decide)).trans out) ((keep 22 (by decide)).trans base) lo hi room
    (Record.keepSlice mat (fun j hj _ => fr j (by omega))) dbl
  rw [show 10*n+15 = 1+(1+((1+(n*10+2))+10)) by omega]
  exact ⟨t,start.seq (next.seq (go.seq last)),ready,addr,fun j hj =>
    (congrFun rest j).trans (fr j hj)⟩

end MatrixAlgorithms.COO.Diffusion
