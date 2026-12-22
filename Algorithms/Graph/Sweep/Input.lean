import Algorithms.Graph.Sweep.Theory
import Algorithms.Graph.Cut.Call
import Algorithms.Matrix.Order.Sort

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D}

/-- The energy layout is the whole input. The permutation and inverse
are followed by tree scratch, later reused for the difference array. -/
abbrev request (G : Graph n m) (x : Vec n) : EnergyInput := ⟨n,m,G,x⟩
abbrev scores (m : ℕ) := m*3+2
abbrev out (n m : ℕ) := scores m+n
abbrev vertices (n m : ℕ) := out n m+1
abbrev ranks (n m : ℕ) := Tournament.rankBase (vertices n m) n
abbrev costs (n m : ℕ) := Tournament.treeBase (vertices n m) n

def Space (w n m : ℕ) := 8 ≤ w ∧ vertices n m+4*n+1 < 2^w

theorem positions : scores m = m*3+2 ∧ out n m = scores m+n ∧
    vertices n m = out n m+1 ∧ ranks n m = vertices n m+n+1 ∧
    costs n m = ranks n m+n := ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Table (G : Graph n m) (x : Vec n) (π : Order n) (s : D) : Prop where
  input : OutputsSlice s.mem 0 (request G x).cells
  order : Tournament.Ranks (vertices n m) π s

theorem Table.keep (h : Table G x π s) (rest : Outside s d (costs n m) n) : Table G x π d := by
  have off := positions (n := n) (m := m)
  have length : (request G x).cells.length = out n m := by
    rw [EnergyInput.size]; change m*3+1+(n+1) = out n m; omega
  exact ⟨keepSlice h.input (fun j hj => rest _ (by omega)),
    ⟨fun i => (rest (vertices n m+i.val) (by omega)).trans (h.order.vertex i),
      fun i => (rest (ranks n m+i.val) (by omega)).trans (h.order.rank i)⟩⟩

theorem keys (cells : OutputsSlice s.mem 0 (request G x).cells) :
    Holds s (scores m) x := fun j => Scan.cell cells ((request G x).vertex j)

theorem edgeCount (cells : OutputsSlice s.mem 0 (request G x).cells) : s.mem 0 = .inl m := by
  apply Scan.cell cells
  simp [request,EnergyInput.cells,EnergyInput.raw,EnergyInput.pack,EnergyInput.edges]

def setup : Block :=
  .seq (.op (.load 8 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 7 (.word 3))) <| .seq (.op (.alu .wordMul 7 ![8,7])) <|
  .seq (.op (.alu .wordAdd 7 ![7,1])) <| .seq (.op (.load 2 7)) <|
  .seq (.op (.alu .wordAdd 7 ![7,1])) <| .seq (.op (.alu .wordAdd 4 ![7,2]))
    (.op (.alu .wordAdd 4 ![4,1]))

theorem setup_spec (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (request G x).cells) (space : Space w n m) :
    ∃ d, Exec w setup s d 9 ∧ Tournament.Input w n (scores m) (vertices n m) d ∧
      d.mem = s.mem := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have size : s.mem (m*3+1) = .inl n := Scan.cell cells (Cut.vertexCount _)
  have hm : m < 2^w := by omega
  have hn : n < 2^w := by omega
  have one : 1 < 2^w := by omega
  have three : 3 < 2^w := by omega
  unfold setup
  refine ⟨_,thenDo 8 (exec_read zero (edgeCount cells) (Nat.two_pow_pos _) (decide_eq_true hm)) <|
    thenDo 7 (exec_word one) <| thenDo 6 (exec_word three) <|
    thenDo 5 (exec_wordMul ?_ ?_ hm three (by omega)) <|
    thenDo 4 (exec_wordAdd (u := m*3) (v := 1) ?_ ?_ (by omega)) <|
    thenDo 3 (exec_read ?_ (a := m*3+1) (v := .inl n) ?_ (by omega) (decide_eq_true hn)) <|
    thenDo 2 (exec_wordAdd (u := m*3+1) (v := 1) ?_ ?_ (by omega)) <|
    thenDo 1 (exec_wordAdd (u := scores m) (v := n) ?_ ?_ (by omega))
      (exec_wordAdd (u := out n m) (v := 1) ?_ ?_ (by omega)),?_,rfl⟩
  all_goals first | rfl | exact size | exact ⟨⟨rfl,rfl⟩,zero,rfl,rfl,by omega,room,by omega⟩



structure Args (n m : ℕ) (s : D) : Prop extends Bounds s m where
  zero : s.regs 0 = .inl 0
  dest : s.regs 4 = .inl (costs n m)
  rank : s.regs 5 = .inl (ranks n m)
  three : s.regs 6 = .inl 3
  two : s.regs 7 = .inl 2
  rows : s.regs 14 = .inl n
  order : s.regs 15 = .inl (vertices n m)
  key : s.regs 16 = .inl (scores m)

theorem Args.keep (h : Args n m s)
    (eq : ∀ i : Reg, Protected i → i ≠ 13 → d.regs i = s.regs i) : Args n m d :=
  ⟨⟨(eq 1 (by decide) (by decide)).trans h.one,(eq 2 (by decide) (by decide)).trans h.len⟩,
    (eq 0 (by decide) (by decide)).trans h.zero,(eq 4 (by decide) (by decide)).trans h.dest,
    (eq 5 (by decide) (by decide)).trans h.rank,(eq 6 (by decide) (by decide)).trans h.three,
    (eq 7 (by decide) (by decide)).trans h.two,(eq 14 (by decide) (by decide)).trans h.rows,
    (eq 15 (by decide) (by decide)).trans h.order,(eq 16 (by decide) (by decide)).trans h.key⟩

def point : Block :=
  .seq (.op (.copy 14 2)) <| .seq (.op (.copy 15 4)) <| .seq (.op (.copy 16 7)) <|
  .seq (.op (.copy 13 6)) <| .seq (.op (.copy 4 6)) <| .seq (.op (.const 6 (.word 3))) <|
  .seq (.op (.copy 7 9)) (.op (.load 2 0))

theorem point_spec (h : Tournament.Header w n (scores m) (vertices n m) s)
    (input : OutputsSlice s.mem 0 (request G x).cells) :
    ∃ d, Exec w point s d 8 ∧ Args n m d ∧ d.regs 13 = .inl (costs n m) ∧ d.mem = s.mem := by
  have off := positions (n := n) (m := m)
  have room := h.room
  have ok : costs n m < 2^w := by omega
  unfold point
  refine ⟨_,thenDo 7 (exec_copy h.len (by omega : n < 2^w)) <|
    thenDo 6 (exec_copy ?_ (by omega : vertices n m < 2^w)) <|
    thenDo 5 (exec_copy ?_ (by omega : scores m < 2^w)) <|
    thenDo 4 (exec_copy ?_ ok) <| thenDo 3 (exec_copy ?_ ok) <|
    thenDo 2 (exec_word (by omega : 3 < 2^w)) <| thenDo 1 (exec_copy ?_ h.wide)
      (exec_read (a := 0) (v := .inl m) ?_ ?_ (Nat.two_pow_pos _)
        (decide_eq_true (by omega : m < 2^w))),?_,?_,rfl⟩
  all_goals first
    | exact h.order | exact h.keys | exact h.tree | exact h.two | exact h.zero
    | exact edgeCount input | exact ⟨⟨h.one,rfl⟩,h.zero,rfl,h.rank,rfl,rfl,rfl,rfl,rfl⟩ | rfl

end
end GraphAlgorithms.Sweep
