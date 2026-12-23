module
public import Computation.Record.Build
public import Computation.Algebraic.Literal
public import Computation.Algebraic.Winner
public import Computation.Parameters.Template
public import Computation.Parameters.Word

/-! Store a fixed-format record containing word literals, rational literals
and live register values. The first two registers are scratch. The
remaining registers survive, so several records can share computed fields. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Parameters

inductive Source (r : ℕ) where
  | word (n : ℕ)
  | rational (q : ℚ)
  | reg (i : Fin r)

namespace Source
variable {r n w p : ℕ} {s : State (r+2)}

def bank (s : State (r+2)) (i : Fin r) := s.regs (i.addNat 2)

def val (s : State (r+2)) : Source r → Cell
  | .word m => .inl m
  | .rational q => .inr q
  | .reg i => bank s i

def fetch : Source r → CPU (r+2)
  | .word m => .op (.const 1 (.word m))
  | .rational q => .op (.const 1 (.rational q))
  | .reg i => .op (.copy 1 (i.addNat 2))

def write (p : ℕ) : List (Source r) → CPU (r+2)
  | [] => .skip
  | z::zs => .seq (fetch z) <| .seq (.op (.const 0 (.word p))) <|
    .seq (.op (.store 0 1)) (write (p+1) zs)

theorem fetch_spec {z : Source r} (valid : admissible w (val s z) = true) :
    Exec w z.fetch s (s.set 1 (val s z)) 1 := by
  cases z with
  | word n => exact exec_word (of_decide_eq_true valid : n < 2^w)
  | rational q => exact exec_rational w q
  | reg i =>
    simp only [val,bank,fetch]
    cases h : s.regs (i.addNat 2) with
    | inl n =>
      simp only [val,bank] at valid
      rw [h] at valid
      exact exec_copy h (of_decide_eq_true valid)
    | inr v => exact exec_realCopy h

theorem write_spec (zs : List (Source r)) (fit : p+zs.length < 2^w)
    (valid : Valid w (zs.map (val s))) :
    ∃ t, Exec w (write p zs) s t (3*zs.length) ∧ Packed t p (zs.map (val s)) ∧
      bank t = bank s ∧ ∀ j, j < p ∨ p+zs.length ≤ j → t.mem j = s.mem j := by
  induction zs generalizing s p with
  | nil => exact ⟨s,.skip,trivial,rfl,fun _ _ => rfl⟩
  | cons z zs ih =>
    rw [List.length_cons] at fit
    rw [List.map_cons] at valid
    let d := (s.set 1 (val s z)).set 0 (.inl p)
    let u := d.write p (val s z)
    have same : bank u = bank s := by
      funext i
      have lo : (i.addNat 2).val = i.val + 2 := rfl
      have zero : (0 : Fin (r+2)).val = 0 := rfl
      have one : (1 : Fin (r+2)).val = 1 := by simp
      simp [u,d,bank,Data.write,Data.set,show i.addNat 2 ≠ 0 by omega,
        show i.addNat 2 ≠ 1 by omega]
    have eq : val u = val s := by funext v; cases v <;> simp [val,same]
    obtain ⟨t,e,out,reg,rest⟩ := ih (s := u) (p := p+1) (by omega)
      (by rw [eq]; exact fun v h => valid v (.tail _ h))
    have first := valid _ (List.mem_cons_self ..)
    have store := Exec.store (k := w) (x := d) (addr := 0) (src := 1) (a := p)
      (by simp [d,Data.set,real,model,address,show p < 2^w by omega]) first
    rw [eq] at out
    rw [List.length_cons,List.map_cons,show 3*(zs.length+1) = 1+(1+(1+3*zs.length)) by omega]
    refine ⟨_,(fetch_spec first).seq ((exec_word (by omega : p < 2^w)).seq (store.seq e)),
      ⟨(rest p (by omega)).trans ?_,out⟩,reg.trans same,?_⟩
    · simp [u,Data.write]
    intro j hj
    rw [rest j (by omega)]
    exact Function.update_of_ne (by omega : j ≠ p) _ _

def emit (p : ℕ) (f : Fin n → Source r) := write p (List.ofFn f)

theorem emit_spec (f : Fin n → Source r) (fit : p+n < 2^w)
    (valid : ∀ i, admissible w (val s (f i)) = true) :
    ∃ t, Exec w (emit p f) s t (3*n) ∧ OutputsSlice t.mem p (List.ofFn (fun i => val s (f i))) ∧
      bank t = bank s ∧ ∀ j, j < p ∨ p+n ≤ j → t.mem j = s.mem j := by
  obtain ⟨t,ex,out,reg,frame⟩ := write_spec (s := s) (p := p) (List.ofFn f)
    (by rwa [List.length_ofFn]) (by
      intro v hv
      rw [List.map_ofFn] at hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact valid i)
  rw [List.map_ofFn] at out
  rw [List.length_ofFn] at ex frame
  exact ⟨_,ex,out.slice,reg,frame⟩

theorem template {α : Type} {k : ℕ} {C : Context α k} {addr : α → ℕ}
    {f : α → Fin n → Source r} (hp : Word C addr)
    (src : ∀ i, Template C (fun x => fetch (f x i))) :
    Template C (fun x => emit (addr x) (f x)) := by
  induction n generalizing addr with
  | zero => simp only [emit,List.ofFn_zero,write]; exact .skip
  | succ n ih =>
    simp only [emit,List.ofFn_succ,write]
    exact .seq (src 0) (.seq (.word 0 hp) (.seq (.op _)
      (ih (addr := fun x => addr x+1) (f := fun x i => f x i.succ)
        (hp.add (.const 1)) (fun i => src i.succ))))

end Source
end RAMLib.Algebraic.Record
