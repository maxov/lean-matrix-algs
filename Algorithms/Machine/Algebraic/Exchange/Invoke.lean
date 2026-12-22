module
public import Algorithms.Machine.Algebraic.Exchange.Borrow

/-! Borrow a protected prefix through eleven caller-selected registers.
The log stays in local scratch space and never reaches the borrowed area. -/
@[expose] public section
namespace RAMLib.Algebraic.Exchange
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {w r p q k j n : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) (r+1)}
variable {a : Fin r}

variable {v m : ℕ} (f : Fin 11 ↪ Fin m) {d : Data (model K less) m}

def call (p q k : ℕ) (c : Code M r) :=
  Registers.rename f ((compiler (p+r) q k).compile (Journal.program c))

theorem call_size (c : Code M r) : (call f p q k c).size ≤ 24*(21*c.size+8) := by
  rw [call,Registers.size]
  apply (size _).trans
  apply Nat.mul_le_mul_left
  rw [Journal.program,Cslib.Program.Code.size]
  exact Nat.add_le_add (Journal.size c) (of_decide_eq_true rfl)

theorem invoke {c : Code M r} (sep : p+r+2^w+2*n ≤ q) (room : q+k < 2^v)
    (len : k ≤ 2^w)
    (regs : d.regs (f 0) = .inl p) (mem : d.regs (f 1) = .inl (p+r))
    (ptr : d.regs (f 6) = .inl (p+r+2^w)) (one : d.regs (f 7) = .inl 1)
    (base : d.regs (f 8) = .inl (p+r+2^w)) (count : d.regs (f 9) = .inl k)
    (valid : ∀ i, i < k → admissible v (d.mem (q+i)) = true)
    (exec : ExecWithin w c (Spill.state r p (memory (p+r) q k d.mem)) y n) :
    ∃ u, ExecWithin v (call f p q k c) d u (24*(28*n+2)) ∧ Returned w p k n d.mem y u.mem ∧
      ∀ i, (∀ j, f j ≠ i) → u.regs i = d.regs i := by
  let z := Registers.view f d
  let buf := memory (p+r) q k d.mem
  let a : Data M 10 := ⟨z.regs ∘ low 10,buf⟩
  have order : p+r+k ≤ q := by omega
  have h : Journal.Holds w v p k n buf n (Spill.state r p buf) a := by
    refine ⟨⟨by omega,regs,mem,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
      one,base,count,by omega,?_,0,ptr,by omega,by omega,fun _ _ _ => rfl,fun _ _ => rfl⟩
    intro l lo hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    change admissible v (d.mem (atIndex (p+r) q k (p+r+i))) = _
    rw [inside order (by omega)]
    exact valid i (by omega)
  obtain ⟨u,go,out⟩ := Journal.run h exec
  have setup : Holds (p+r) q k a z := ⟨fun _ => rfl,fun _ => rfl⟩
  obtain ⟨t,e,post⟩ := run order room setup go
  exact Registers.call f (P := fun s => Returned w p k n d.mem y s.mem)
    ⟨t,e,returned sep len out post⟩

end RAMLib.Algebraic.Exchange
