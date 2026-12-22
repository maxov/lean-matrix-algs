import Algorithms.Machine.Record.Broadcast
import Algorithms.Machine.Memory.Scratch
import Algorithms.Foundations.Sequence.BlockLabels
import Algorithms.Matrix.Core.Memory

/-! Broadcast the first index in each length-prefixed group. The result
is a stream of two-word records suitable for indexed scatter. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.GroupStream
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Sequence RAMLib.Algebraic

variable {V : Type} {n w p q a : ℕ} {s : D} (e : V ≃ Fin n)

def keys (g : V × List V) : Cells := (g.1 :: g.2).map fun v => .inl (e v).val

def input (g : V × List V) : Cells := .inl (g.2.length+1) :: keys e g

def output (g : V × List V) : Cells :=
  (BlockLabels.entries g).flatMap fun z => [.inl (e z.1).val,.inl (e z.2).val]

theorem keys_length (g : V × List V) : (keys e g).length = g.2.length+1 := by simp [keys]

theorem output_eq (g : V × List V) : output e g = Record.withFirst (keys e g) := by
  simp [output,BlockLabels.entries,Record.withFirst,keys,List.flatMap_map]

theorem output_length (g : V × List V) : (output e g).length = (g.2.length+1)*2 := by
  rw [output,Record.cells_length (n := 2) _ (fun _ => rfl),BlockLabels.entries,List.length_map,
    List.length_cons]

def emitGroup : Block :=
  .seq (Record.read 3 1 [6]) <| .seq (.op (.alu .wordAdd 6 ![3,6]))
    (Record.broadcast 3 1 6 5 8 9)

theorem emitGroup_spec (fit : n < 2^w) (g : V × List V) (one : s.regs 1 = .inl 1)
    (cur : s.regs 3 = .inl p) (stop : s.regs 7 = .inl a) (out : s.regs 5 = .inl q)
    (hi : a < 2^w) (endAt : p+(input e g).length ≤ a)
    (room : q+(output e g).length < 2^w)
    (sep : p+(input e g).length ≤ q ∨ q+(output e g).length ≤ p)
    (src : OutputsSlice s.mem p (input e g)) :
    ∃ t, ExecWithin w emitGroup s t ((g.2.length+1)*8+7) ∧ t.regs 1 = .inl 1 ∧
      t.regs 3 = .inl (p+(input e g).length) ∧ t.regs 7 = .inl a ∧
      t.regs 5 = .inl (q+(output e g).length) ∧ OutputsSlice t.mem q (output e g) ∧
      ∀ j, j < q ∨ q+(output e g).length ≤ j → t.mem j = s.mem j := by
  have sz : (input e g).length = 1+(g.2.length+1) := by rw [input,List.length_cons,keys_length]; omega
  rw [sz,← Nat.add_assoc] at endAt
  rw [sz,← Nat.add_assoc,output_length] at sep ⊢
  rw [output_length] at room
  rw [input,outputsSlice_cons] at src
  obtain ⟨d,start,next,vals,k,mem⟩ := Record.read_spec (ptr := 3) (one := 1) [6] cur one
    (by decide) (by decide) (by decide) (by decide)
    (by simp; omega : p+([6] : List (Fin 24)).length < 2^w)
    (vs := [.inl (g.2.length+1)]) rfl ⟨src.1,trivial⟩ (by simp [Record.Valid,admissible]; omega)
  simp only [List.map_cons,List.map_nil,List.cons.injEq,List.length_cons,List.length_nil] at vals next
  have add := exec_wordAdd (dst := 6) next vals.1 (endAt.trans_lt hi)
  let u := d.set 6 (.inl (p+1+(g.2.length+1)))
  have valid : Record.Valid w (keys e g) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true ((e y).isLt.trans fit)
  obtain ⟨t,run,ptr,dst,data,rest⟩ := Record.broadcast_spec (s := u) (src := 3) (stop := 6)
    (one := 1) (dst := 5) (item := 8) (tag := 9) (p := p+1) (q := q) valid next
    (by rw [keys_length]; rfl) ((k 1 (by decide) (by decide)).trans one)
    ((k 5 (by decide) (by decide)).trans out) (by rw [keys_length]; exact endAt.trans_lt hi)
    (by rw [keys_length]; exact room) (by rw [keys_length]; omega)
    (by change OutputsSlice d.mem _ _; rw [mem]; exact src.2) (by decide)
  rw [keys_length] at run ptr dst rest
  have go := start.within.seq (add.within.seq run)
  rw [← output_eq] at data
  refine ⟨t,go.mono (by simp; omega),(Frame.saved go 1 (by rfl)).trans one,ptr,
    (Frame.saved go 7 (by rfl)).trans stop,dst,data,?_⟩
  exact fun j hj => (rest j hj).trans (congrFun mem _)

def emitAll : Block := .loop (belowLength 3 7) emitGroup

def size (gs : List (V × List V)) := (gs.flatMap BlockLabels.entries).length

theorem bounds (gs : List (V × List V)) :
    (gs.flatMap (input e)).length ≤ size gs*2 ∧
    (gs.flatMap (output e)).length = size gs*2 ∧
    (gs.map (fun g => (g.2.length+1)*8+7+2)).sum ≤ size gs*17 := by
  induction gs with
  | nil => simp [size]
  | cons g gs ih =>
    have len : size (g :: gs) = g.2.length+1+size gs := by
      simp [size,BlockLabels.entries]
      omega
    simp only [List.flatMap_cons,List.length_append,output_length,len,List.map_cons,List.sum_cons]
    have : (input e g).length = g.2.length+1+1 := by rw [input,List.length_cons,keys_length]
    omega

theorem emitAll_spec (fit : n < 2^w) (gs : List (V × List V)) (one : s.regs 1 = .inl 1)
    (cur : s.regs 3 = .inl p) (stop : s.regs 7 = .inl (p+(gs.flatMap (input e)).length))
    (out : s.regs 5 = .inl q) (hi : p+(gs.flatMap (input e)).length < 2^w)
    (room : q+size gs*2 < 2^w) (sep : p+(gs.flatMap (input e)).length ≤ q ∨ q+size gs*2 ≤ p)
    (src : OutputsSlice s.mem p (gs.flatMap (input e))) :
    ∃ t, ExecWithin w emitAll s t (size gs*17+2) ∧
      t.regs 5 = .inl (q+size gs*2) ∧ OutputsSlice t.mem q (gs.flatMap (output e)) ∧
      ∀ j, j < q ∨ q+size gs*2 ≤ j → t.mem j = s.mem j := by
  obtain ⟨_,len,cost⟩ := bounds e gs
  obtain ⟨t,run,_,_,_,ptr,data,rest⟩ := Record.transformCost_spec (src := 3) (last := 7)
    (dst := 5) (body := emitGroup) (xs := gs) (p := p) (q := q)
    (fun g => (g.2.length+1)*8+7) (input e) (output e) (fun _ => Nat.zero_lt_succ _)
    (fun d => d.regs 1 = .inl 1) (fun g _ _ _ _ h c f d _ => emitGroup_spec e fit g h c f d hi)
    hi (by rw [len]; exact room) rfl (by rw [len]; exact sep) one cur stop out src
  rw [len] at ptr rest
  exact ⟨t,run.mono (Nat.add_le_add_right cost _),ptr,data,rest⟩

end MatrixAlgorithms.Indexed.GroupStream
