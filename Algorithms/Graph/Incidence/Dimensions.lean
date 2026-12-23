import Algorithms.Graph.Incidence.Degree
import Algorithms.Machine.Memory.Scratch

/-! Read both dimensions of an encoded graph. The first length is
the edge count. The vertex count follows three columns of length m,
each preceded by its own length word. -/
noncomputable section
namespace GraphAlgorithms.Edges
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {r w : ℕ} {s : Data real r}

def dimensions (m n tmp : Fin r) : Code real r :=
  .seq (.seq (.op (.const m (.word 0))) (.op (.load m m))) <|
  .seq (.op (.const tmp (.word 1))) <| .seq (.op (.alu .wordAdd n ![m,tmp])) <|
  .seq (.op (.const tmp (.word 3))) <| .seq (.op (.alu .wordMul n ![tmp,n]))
    (.op (.load n n))

theorem dimensions_spec (a : Input) {m n tmp : Fin r} (mn : m ≠ n) (mt : m ≠ tmp) (nt : n ≠ tmp)
    (stored : OutputsSlice s.mem 0 (graphEnc.encode a)) (room : COO.width a.m+a.n < 2^w) :
    ∃ t, Exec w (dimensions m n tmp) s t 7 ∧ t.regs m = .inl a.m ∧ t.regs n = .inl a.n ∧
      Frame {m,n,tmp} ∅ s t := by
  let d : D := ⟨fun _ => .inl 0,s.mem⟩
  change OutputsSlice d.mem 0 (graphEnc.encode a) at stored
  obtain ⟨triples,num⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode a.G.coords.triples)
    (r := [.inl a.n]) stored
  have len := (COO.unpack_arrays (A := a.G.coords) triples).1
  rw [zero_add,COO.triples_length,outputsSlice_cons] at num
  have eq : COO.height a.m = 3*(a.m+1) := by unfold COO.height COO.weights COO.columns; omega
  rw [eq] at num
  unfold COO.width at room
  rw [eq] at room
  have fit : 3*(a.m+1) < 2^w := by omega
  let b := (s.set m (.inl 0)).set m (.inl a.m)
  have read : Exec (M := real) w (.seq (.op (.const m (.word 0))) (.op (.load m m))) s b 2 :=
    (exec_word (dst := m) (Nat.two_pow_pos w)).seq (exec_read (a := 0) (addr := m) (by simp [Data.set])
      len (Nat.two_pow_pos w) (decide_eq_true (show a.m < 2^w by omega)))
  have mul := exec_wordAdd (dst := n) (x := b.set tmp (.inl 1)) (a := m) (b := tmp)
    (u := a.m) (v := 1) (by simp [Data.set,mt,b]) (by simp [Data.set]) (by omega : a.m+1 < 2^w)
  let c := ((b.set tmp (.inl 1)).set n (.inl (a.m+1))).set tmp (.inl 3)
  have index := exec_wordMul (s := c) (dst := n) (a := tmp) (b := n)
    (by simp [c,Data.set]) (by simp [c,Data.set,nt]) (by omega) (by omega) fit
  have last := exec_read (s := c.set n (.inl (3*(a.m+1)))) (dst := n) (addr := n)
    (by simp [Data.set]) (show _ = .inl a.n from num.1) fit
    (decide_eq_true (by omega : a.n < 2^w))
  let t := (c.set n (.inl (3*(a.m+1)))).set n (.inl a.n)
  have run : Exec w (dimensions m n tmp) s t 7 := by
    exact read.seq ((exec_word (by omega : 1 < 2^w)).seq
        (mul.seq ((exec_word (by omega : 3 < 2^w)).seq (index.seq last))))
  exact ⟨t,run,by simp [t,c,b,Data.set,mn,mt],by simp [t,Data.set],
    Frame.scratch run.within _ (by simp [dimensions,Cslib.Program.Code.ops,Frame.destination])⟩

end GraphAlgorithms.Edges
