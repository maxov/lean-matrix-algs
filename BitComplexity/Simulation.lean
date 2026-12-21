import BitComplexity.LoopTrace

/-! A fixed unclocked tape loop, parameterized by charged input
preparation and final result extraction. The bound is indexed by
the source execution length and an upper bound on input bits. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w : ℕ}

variable {p : Program M r} {s t : State M r} {v : ℕ ⊕ ℚ}
variable {X Y : Type} [Format X] [Format Y] {f : X → Cursor} {g : Cursor → Y}

def prepare (start : Proc f) := (Proc.const X true).pair start

def program (p : Program M r) (start : Proc f) (finish : Proc g) : Wire.Op :=
  .seq (prepare start).code (.seq (.loop (dispatchCode p 0).code) finish.code)

def budget (p : Program M r) (start : Proc f) (finish : Proc g) (steps size : ℕ) :=
  limit finish.code
    ((fun x => limit (dispatchCode p 0).code (x+2))^[steps]
      (limit (prepare start).code size) + 2)

def Priced (code : Wire.Op) (d e : Word) (price : ℕ) :=
  ∃ l k, Run code d e l ∧ Wire.Executes code d e k ∧ k ≤ ticks l ∧ ticks l + e.length ≤ price

theorem priced (start : Proc f) (finish : Proc g) (x : X)
    (run : Runs w p (state (f x)) t n) (halt : step w p t = .halt v)
    {N T : ℕ} (input : (encode x).length ≤ N) (steps : n+1 ≤ T) :
    ∃ z, decode z.2 = t.data ∧ val (result z) = v ∧
      Priced (program p start finish) (encode x) (encode (g z)) (budget p start finish T N) := by
  obtain ⟨z,l,store,out,h⟩ := trace run halt rfl
  obtain ⟨a,beginning⟩ := (prepare start).runs x []
  obtain ⟨b,ending⟩ := finish.runs z []
  simp only [List.append_nil] at beginning ending
  change Paid _ _ (true::encode (f x)) _ at beginning
  have all : Run (program p start finish) (encode x) (encode (g z)) (a++(l++b)) :=
    .seq beginning.run (.seq h.run ending.run)
  obtain ⟨k,le,exec⟩ := execute all
  refine ⟨z,store,out,_,k,all,exec,le,?_⟩
  have b₁ := beginning.cost 0 N (by omega)
  have b₂ := h.cost T _ _ steps b₁
  have b₃ := ending.cost _ _ b₂
  simpa [budget,ticks,Nat.add_assoc] using b₃

end
end BitComplexity.Wire.RAM
