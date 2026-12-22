module

public import Algorithms.Machine.Randomness.Sampling.Tape
public import CslibFrontier.Probability.Product
import CslibFrontier.Computability.WordRAM.Randomized.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith

/-! Generate one uniform b-bit word by a single inclusive word query
or by a loop of b fair queries. Both implementations use register 6
for the result, preserve memory and leave the outer loop counter alone. -/
@[expose] public section
namespace RAMLib.Words
open Cslib Cslib.Probability Cslib.WordRAM
open scoped Randomized
noncomputable section

inductive Source | word | bit

abbrev State := Data 11
abbrev Block := Code .standard 11

abbrev acc : Fin 11 := 6
abbrev idx : Fin 11 := 7
abbrev coin : Fin 11 := 8
abbrev one : Fin 11 := 1

def tick : Block := ram[coin ← rand one; acc ← acc + acc; acc ← acc + coin; idx ← idx + one]
def pack : Block := .loop (.lt 7 4) tick
def draw : Source → Block
  | .word => .rand 6 5
  | .bit => .seq (.op (.copy 6 0)) (.seq (.op (.copy 7 0)) pack)

def per : Source → ℕ → ℕ
  | .word,_ => 1
  | .bit,b => 6*b+4

def calls : Source → ℕ → ℕ
  | .word,_ => 1
  | .bit,b => b

def bound : Source → ℕ → ℕ
  | .word,b => 2^b-1
  | .bit,_ => 1

structure Config (b : ℕ) (x : State) : Prop where
  zero : x.regs 0 = 0
  one : x.regs 1 = 1
  width : x.regs 4 = b
  cap : x.regs 5 = 2^b-1

def Ready (b : ℕ) (x y : State) :=
  Config b y ∧ y.regs 6 < 2^b ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧
  y.regs 9 = x.regs 9 ∧ y.mem = x.mem

variable {w b : ℕ} {x : State}

def update (x : State) (j : ℕ) :=
  (((x.set 8 j).set 6 (x.regs 6 + x.regs 6)).set 6 (x.regs 6 + x.regs 6 + j)).set 7
    (x.regs 7 + 1)

private theorem pack_law (wide : Fits w (2^b)) :
    ∀ (d : ℕ) (x : State), Config b x → x.regs 7 + d = b →
    x.regs 6 < 2^(x.regs 7) →
    ExecRandLaw w pack x (Ready b x) (6*d+2) d (fun y => y.regs 6)
      ((PMF.uniformOfFintype (Fin (2^d))).map fun z => x.regs 6 * 2^d + z.val)
  | 0,x,h,e,lt => by
    have same : (fun z : Fin (2^0) => x.regs 6 * 2^0 + z.val) =
        Function.const _ (x.regs 6) := by
      funext z
      have := z.isLt
      simp at *
    rw [same,PMF.map_const]
    have done : ¬(Cond.lt 7 4).Holds x := by simp [Cond.Holds,h.width,← e]
    exact ExecRandLaw.loop_exit done ⟨h,by simpa [← e] using lt,rfl,rfl,rfl,rfl⟩
  | d+1,x,h,e,lt => by
    have ho := h.one
    have room : x.regs 7 + 1 ≤ b := by omega
    have lim := Nat.pow_le_pow_right (by decide : 0 < 2) room
    rw [pow_succ] at lim
    have hs : 1 < 2^w := (Nat.one_le_two_pow).trans_lt wide
    have inc : x.regs 7 + 1 < 2^w := room.trans_lt ((Nat.lt_two_pow_self).trans wide)
    have rest (j : Fin (x.regs 1 + 1)) :
        ExecWithin w (ram[acc ← acc + acc; acc ← acc + coin; idx ← idx + one])
          (x.set 8 j.val) (update x j.val) 3 :=
      WP.execWithin (c := ram[acc ← acc + acc; acc ← acc + coin; idx ← idx + one]) (by
        have := j.isLt
        unfold Fits at wide
        wram_exec * [ho,one,acc,idx,coin]
        rfl)
    have body := ExecRandLaw.rand_seq (w := w) (f := fun y => y.regs 6)
      (P := fun y => ∃ j < 2, y = update x j) (y := fun j => update x j.val)
      (ho ▸ hs) rest (fun j => ⟨j.val,by omega,rfl⟩)
    have ok : (Cond.lt 7 4).Holds x := by simp [Cond.Holds,h.width]; omega
    have run := ExecRandLaw.loop_iter (Q := Ready b x)
      (κ := fun u => (PMF.uniformOfFintype (Fin (2^d))).map fun z => u * 2^d + z.val)
      ok body (fun y ⟨j,hj,hy⟩ => by
        subst y
        have next := pack_law wide d (update x j) ⟨h.zero,h.one,h.width,h.cap⟩
          (by change x.regs 7 + 1 + d = b; omega)
          (by change x.regs 6 + x.regs 6 + j < 2^(x.regs 7 + 1); rw [pow_succ]; omega)
        exact next.mono (fun _ h => h) le_rfl le_rfl)
    refine (run.congr_law ?_).mono (fun _ h => h) (by omega) (by omega)
    rw [PMF.bind_map]
    let eq : Fin (x.regs 1+1) × Fin (2^d) ≃ Fin (2^(d+1)) :=
      finProdFinEquiv.trans (finCongr (by rw [ho,pow_succ,Nat.mul_comm]))
    relabel_uniform eq with z
    change (x.regs 6 + x.regs 6 + z.1.val) * 2^d + z.2.val =
      x.regs 6 * 2^(d+1) + (z.2.val + 2^d * z.1.val)
    ring


/-- Same observed law. Only the time and the allowed oracle calls differ. -/
theorem draw_law (s : Source) (h : Config b x) (wide : Fits w (2^b)) :
    ExecRandLaw w (draw s) x (Ready b x) (per s b) (calls s b)
      (fun y => y.regs 6) ((PMF.uniformOfFintype (Fin (2^b))).map Fin.val) := by
  cases s with
  | word =>
    have pos := Nat.two_pow_pos b
    have eq : x.regs 5+1 = 2^b := by rw [h.cap]; omega
    have fit : Fits w (x.regs 5) := by unfold Fits at *; omega
    have h₁ := ExecRandLaw.rand (dst := 6) (B := .standard) (f := fun y => y.regs 6)
      (P := Ready b x) fit (fun j => ⟨⟨h.zero,h.one,h.width,h.cap⟩,by
        change j.val < 2^b; rw [← eq]; exact j.isLt,rfl,rfl,rfl,rfl⟩)
    refine h₁.congr_law ?_
    relabel_uniform (finCongr eq) with z
  | bit =>
    let y := (x.set 6 (x.regs 0)).set 7 (x.regs 0)
    have hp := pack_law wide b y ⟨h.zero,h.one,h.width,h.cap⟩
      (by change x.regs 0+b = b; rw [h.zero,zero_add])
      (by change x.regs 0 < 2^x.regs 0; rw [h.zero]; decide)
    have run := ExecRandLaw.seq_det (.copy (s := 0) (d := 6))
      (ExecRandLaw.seq_det (.copy (s := 0) (d := 7)) hp)
    refine (run.congr_law ?_).mono (fun _ h => h) (by simp only [per]; omega) le_rfl
    have hz : y.regs 6 = 0 := h.zero
    simp [hz]

end
end RAMLib.Words
