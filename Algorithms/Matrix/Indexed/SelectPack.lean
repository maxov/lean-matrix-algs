import Algorithms.Matrix.Indexed.Select
import Algorithms.Machine.Record.Prepend

/-! Emit a length-prefixed array without knowing the number of surviving
entries ahead of time. The returned cursor points just past the payload. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Select
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p q : ℕ} {s t : D} {x : Vec n} {y : Fin n → ℕ ⊕ ℝ} {src : Option Reg}

abbrev Saved (r : Reg) := Fixed r ∧ r ≠ 12 ∧ r ≠ 13

def Source (s : D) (p : ℕ) (y : Fin n → ℕ ⊕ ℝ) (src : Option Reg) :=
  Column s p y src ∧ ∀ r ∈ src, Saved r

theorem Source.preserve (h : Source s p y src) (le : p ≤ q)
    (reg : ∀ r, Saved r → t.regs r = s.regs r) (mem : ∀ i, i < p → t.mem i = s.mem i) :
    Source t q y src := by
  refine ⟨?_,h.2⟩
  cases src with
  | none => exact h.1
  | some r =>
    obtain ⟨fixed,b,atB,fit,data⟩ := h.1
    exact ⟨fixed,b,(reg _ (h.2 r rfl)).trans atB,fit.trans le,fun i =>
      (mem _ (by omega)).trans (data i)⟩

def packed (x : Vec n) (y : Fin n → ℕ ⊕ ℝ) : Cells :=
  .inl (selected x).length :: (selected x).map y

theorem packed_length (x : Vec n) (y : Fin n → ℕ ⊕ ℝ) :
    (packed x y).length = (selected x).length+1 := by simp [packed]

def pack (src : Option Reg) : Block :=
  .seq (.op (.alu .wordAdd 4 ![4,1])) <| .seq (.op (.copy 12 4)) <|
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 11 (.rational 0))) <|
  .seq (run src) <| .seq (.op (.alu .wordSub 13 ![4,12])) (Record.prepend 12 1 [13])

theorem pack_spec (h : Bounds s n) (dest : s.regs 4 = .inl p)
    (a : Source s p y src) (valid : ∀ i, admissible w (y i))
    (base : s.regs 6 = .inl q) (before : q+n ≤ p) (data : Holds s q x)
    (room : p+(packed x y).length < 2^w) :
    ∃ t, ExecWithin w (pack src) s t (n*11+9) ∧
      t.regs 4 = .inl (p+(packed x y).length) ∧ OutputsSlice t.mem p (packed x y) ∧
      (∀ r, Saved r → t.regs r = s.regs r) ∧ Outside s t p (packed x y).length := by
  rw [packed_length] at room
  let k := (selected x).length
  have fit : p+1+k < 2^w := by omega
  have inc := exec_wordAdd (dst := 4) dest h.one (by omega : p+1 < 2^w)
  let d := s.set 4 (.inl (p+1))
  have save := exec_copy (s := d) (a := 4) (dst := 12) rfl (by omega : p+1 < 2^w)
  let e := ((d.set 12 (.inl (p+1))).set 3 (.inl 0)).set 11 (.inr 0)
  have setup (r) (hr : Saved r) : e.regs r = s.regs r := by
    have ne := (by decide : ∀ r : Reg, Saved r → r ≠ 11 ∧ r ≠ 3 ∧ r ≠ 12 ∧ r ≠ 4) r hr
    simp [e,d,Data.set,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2]
  obtain ⟨u,loop,cur,out,same,fr⟩ := run_spec (s := e) (x := x) (p := p+1)
    ⟨h.one,h.len⟩ rfl rfl rfl (a.preserve (by omega) setup (fun _ _ => rfl)).1 valid
    base (by omega) data fit
  have addr : u.regs 12 = .inl (p+1) := same 12 (by decide)
  have count := exec_wordSub (dst := 13) cur addr fit (by omega)
  rw [Nat.add_sub_cancel_left] at count
  let v := u.set 13 (.inl k)
  have val : Record.Valid w [Sum.inl (β := ℝ) k] := by
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact decide_eq_true (by omega : k < 2^w)
  obtain ⟨t,header,_,result,frame⟩ := Record.prepend_spec (s := v) (p := p)
    (ptr := 12) (one := 1) [13] addr ((same 1 (by decide)).trans h.one)
    (by decide) (by decide) (by simp; omega) rfl val (tail := (selected x).map y) out
  have whole : ExecWithin w (pack src) s t (1+(1+(1+(1+((n*11+2)+(1+2)))))) :=
    inc.within.seq (save.within.seq ((exec_word (Nat.two_pow_pos w)).within.seq
      (exec_zero.within.seq (loop.seq (count.seq header).within))))
  rw [packed_length]
  refine ⟨t,whole.mono (by omega),?_,result,?_,?_⟩
  · rw [show p+(k+1) = p+1+k by omega]
    exact (frame.reg 4 (by decide)).trans cur
  · intro r hr
    have eq : v.regs r = u.regs r := by simp [v,Data.set,hr.2.2]
    exact (frame.reg _ hr.2.1).trans (eq.trans ((same r hr.1).trans (setup _ hr)))
  intro i hi
  exact (frame.mem i (by simp; omega)).trans (fr i (by omega))

abbrev FieldSpec (n : ℕ) := Option Reg × (Fin n → ℕ ⊕ ℝ)

def packMany : List (Option Reg) → Block
  | [] => .skip
  | r::rs => .seq (pack r) (packMany rs)

def payload (x : Vec n) (ys : List (FieldSpec n)) : Cells :=
  ys.flatMap fun z => packed x z.2

theorem payload_length (x : Vec n) (ys : List (FieldSpec n)) :
    (payload x ys).length = ys.length * ((selected x).length + 1) :=
  Record.cells_length _ (fun _ => packed_length _ _) ys

theorem packMany_spec (ys : List (FieldSpec n)) (h : Bounds s n) (dest : s.regs 4 = .inl p)
    (cols : ∀ a ∈ ys, Source s p a.2 a.1 ∧ ∀ i, admissible w (a.2 i))
    (base : s.regs 6 = .inl q) (before : q+n ≤ p) (data : Holds s q x)
    (room : p+(payload x ys).length < 2^w) :
    ∃ t, ExecWithin w (packMany (ys.map Prod.fst)) s t (ys.length*(n*11+9)) ∧
      t.regs 4 = .inl (p+(payload x ys).length) ∧ OutputsSlice t.mem p (payload x ys) ∧
      (∀ r, Saved r → t.regs r = s.regs r) ∧ Outside s t p (payload x ys).length := by
  induction ys generalizing p s with
  | nil =>
    exact ⟨s,by simp [packMany]; exact ⟨0,le_rfl,.skip⟩,by simpa [payload] using dest,
      by simp [payload,OutputsSlice],fun _ _ => rfl,fun _ _ => rfl⟩
  | cons a ys ih =>
    have eq : payload x (a::ys) = packed x a.2 ++ payload x ys := rfl
    rw [eq,List.length_append] at room
    obtain ⟨ok,fit⟩ := cols a (.head _)
    obtain ⟨d,first,cur,out,reg,fr⟩ := pack_spec h dest ok fit base before data (by omega)
    have rest (b) (hb : b ∈ ys) := cols b (.tail _ hb)
    obtain ⟨t,later,ptr,tail,regs,mem⟩ := ih (s := d) (p := p+(packed x a.2).length)
      ⟨(reg 1 (by decide)).trans h.one,(reg 2 (by decide)).trans h.len⟩ cur
      (fun b hb => ⟨(rest b hb).1.preserve (Nat.le_add_right ..) reg
        (fun i hi => fr _ (.inl hi)),(rest b hb).2⟩) ((reg 6 (by decide)).trans base)
      (by omega) (fun i => (fr _ (.inl (by omega))).trans (data i)) (by omega)
    rw [eq,List.length_append,← Nat.add_assoc,List.length_cons,Nat.succ_mul,Nat.add_comm (_*_)]
    refine ⟨t,first.seq later,ptr,joinSlices (Record.keepSlice out ?_) tail,
      fun r hr => (regs r hr).trans (reg r hr),fun i hi => (mem i (by omega)).trans (fr i (by omega))⟩
    intro i _ hi
    exact mem i (.inl hi)

end MatrixAlgorithms.Indexed.Select
