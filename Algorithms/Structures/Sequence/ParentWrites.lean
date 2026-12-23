module
public import Algorithms.Structures.Sequence.ParentTable

/-! Apply a contiguous log of parent-table writes on Frontier. Each
triple carries a destination, a parent address and an offset. The
destination must be in the table and the log is stored after it. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathLookup
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence

variable {α : Type} {w b p q : ℕ} {a : Layout α} {g : Guide α} {s : State} {u : Write α}

def takeWord (r : Fin 7) : Code real 7 :=
  .seq (.op (.load r 3)) (.op (.alu .wordAdd 3 ![3,1]))

def readTriple : Code real 7 :=
  .seq (takeWord 2) (.seq (takeWord 4) (takeWord 5))

def applyWrites : Code real 7 :=
  .loop (belowLength 3 6) (.seq readTriple writePair)

structure Head (s : State) (p q : ℕ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  ptr : s.regs 3 = .inl p
  stop : s.regs 6 = .inl q

structure Encodes (a : Layout α) (s : State) (p : ℕ) (u : Write α) : Prop where
  addr : s.mem p = .inl (a.addr u.level u.key)
  link : s.mem (p+1) = .inl (next a.addr u.level u.parent).1
  off : s.mem (p+2) = .inl (next a.addr u.level u.parent).2

def LogAt (a : Layout α) (s : State) (p : ℕ) : Log α → Prop
  | [] => True
  | u::us => Encodes a s p u ∧ LogAt a s (p+3) us

theorem LogAt.keep {t : State} {us : Log α} (h : LogAt a s p us)
    (same : ∀ j ≥ p, t.mem j = s.mem j) : LogAt a t p us := by
  induction us generalizing p with
  | nil => trivial
  | cons u us ih =>
    obtain ⟨e,h⟩ := h
    exact ⟨⟨(same p le_rfl).trans e.addr,(same _ (by omega)).trans e.link,
      (same _ (by omega)).trans e.off⟩,ih h (fun j hj => same j (by omega))⟩

theorem read_spec (hd : Head s p q) (len : p+3 < 2^w)
    (room : a.room w b) (ok : Fits b w u) (m : Encodes a s p u) :
    ∃ t, Exec w readTriple s t 6 ∧ Head t (p+3) q ∧ Inputs a u t ∧ t.mem = s.mem := by
  obtain ⟨fp,fd⟩ := ok.words room
  have range := (a.range room _ ok.1 u.key).2
  refine ⟨_,thenDo 4 ((exec_read hd.ptr m.addr (by omega) (decide_eq_true (by omega))).seq
    (exec_wordAdd (u := p) (v := 1) (by exact hd.ptr) (by exact hd.one) (by omega))) <|
    thenDo 2 ((exec_read (a := p+1) (v := .inl (next a.addr u.level u.parent).1) rfl (by exact m.link) (by omega) (decide_eq_true fp)).seq
    (exec_wordAdd (u := p+1) (v := 1) rfl (by exact hd.one) (by omega))) <|
    (exec_read (a := p+2) (v := .inl (next a.addr u.level u.parent).2) rfl (by exact m.off) (by omega) (decide_eq_true fd)).seq
    (exec_wordAdd (u := p+2) (v := 1) rfl (by exact hd.one) len),
    ⟨hd.zero,hd.one,rfl,hd.stop⟩,⟨hd.zero,hd.one,rfl,rfl,rfl⟩,rfl⟩

theorem apply_spec [DecidableEq α] (us : Log α) (table : Stored w b a.addr g s)
    (low : a.start + 2*(b*a.size) ≤ p) (high : p+3*us.length < 2^w)
    (hd : Head s p (p+3*us.length)) (m : LogAt a s p us)
    (ok : ∀ u ∈ us, Fits b w u) :
    ∃ t, Exec w applyWrites s t (12*us.length+2) ∧
      Stored w b a.addr (g.run us) t ∧
      Head t (p+3*us.length) (p+3*us.length) ∧
      ∀ j, j < a.start ∨ a.start + 2*(b*a.size) ≤ j → t.mem j = s.mem j := by
  induction us generalizing s p g with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero] at hd high ⊢
    exact ⟨s,.loop_exit ((wordLt_eval high high hd.ptr hd.stop).trans (by simp)),
      table,hd,fun _ _ => rfl⟩
  | cons u us ih =>
    have fit := ok u (by simp)
    have len : p+3 < 2^w := by rw [List.length_cons] at high; omega
    have room : a.room w b := low.trans (by omega)
    obtain ⟨d,read,header,regs,mem⟩ := read_spec hd len room fit m.1
    obtain ⟨e,write,tab,z,o,c,l,frame⟩ := write_spec (table.frame mem) room fit regs
    have upper : a.addr u.level u.key + 1 < a.start + 2*(b*a.size) := by
      have last := Nat.mul_le_mul_right a.size fit.1
      rw [Nat.succ_mul] at last
      have := (a.label u.key).isLt
      unfold Layout.addr
      omega
    have lower : a.start ≤ a.addr u.level u.key := Nat.le_add_right _ _
    have same (j) (h : j < a.start ∨ a.start + 2*(b*a.size) ≤ j) : e.mem j = s.mem j :=
      (frame j (by omega) (by omega)).trans (congrFun mem j)
    have limit : p+3*(u::us).length = p+3 + 3*us.length := by rw [List.length_cons]; omega
    have step : Head e (p+3) (p+3+3*us.length) :=
      ⟨z.trans header.zero,o.trans header.one,c.trans header.ptr,
        l.trans (header.stop.trans (congrArg Sum.inl limit))⟩
    obtain ⟨t,tail,done,last,keep⟩ := ih tab (by omega) (by omega) step
      (LogAt.keep m.2 (fun j h => same j (by omega))) (fun v hv => ok v (.tail _ hv))
    have yes := wordLt_eval (by omega : p < 2^w) high hd.ptr hd.stop
    rw [show 12*(u::us).length+2 = (6+4)+(12*us.length+2)+2 by rw [List.length_cons]; omega]
    refine ⟨t,.loop_iter (yes.trans (by simp)) (read.seq write) tail,done,
      by rwa [limit],?_⟩
    intro j hj
    exact (keep j hj).trans (same j hj)

end RAMLib.Algebraic.PathLookup
