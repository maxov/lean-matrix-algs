import Algorithms.Graph.FairFlow.Execution
import Algorithms.Machine.Randomness.Online.Buffer
import Algorithms.Machine.Randomness.Online.Event

/-! Install the signs directly in the algebraic machine. Use the same
online source, deadline and private workspace model as the low-degree
Kyng–Sachdeva factorization. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Cslib RAMLib RAMLib.Online RAMLib.Online.Flat

def coinSource (b : ℕ) : Online.Source := ⟨.word,signWidth b,1,sign_wide b⟩

def coinSlots : Fin 6 ↪ Fin 6 := Function.Embedding.refl _

def coinStart (n : ℕ) (mem : ℕ → ℕ ⊕ ℝ) : Data 6 :=
  ⟨![.inl 0,.inl n,.inl 0,.inl 1,.inl 0,.inl 0],mem⟩

def coinProgram := (Buffer.fill coinSlots).program (coinSlots 0)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Network V E} {b : ℕ}

theorem Input.coin_contract (h : G.Input b) (e : V ≃ Fin (Fintype.card V))
    (mem : ℕ → ℕ ⊕ ℝ) :
    let n := signCount b (Fintype.card V)
    let s := coinSource b
    let x := coinStart n mem
    Contract (step s coinProgram) (0,x) Random.mean
      (Buffer.Output s coinSlots 0 x (signLayout b e)) (15*n+3) n (15*n+3) 0 := by
  let n := signCount b (Fintype.card V)
  have start : Buffer.Input (coinSource b) coinSlots 0 n (coinStart n mem) :=
    ⟨h.sign_fit,rfl,rfl,rfl,rfl⟩
  have fit : (Buffer.fill coinSlots).size < 2^(coinSource b).width :=
    lt_of_lt_of_le (by decide : (Buffer.fill coinSlots).size < 2^23)
      (Nat.pow_le_pow_right (by decide) (by change 23 ≤ 5*b+23; omega))
  have cost : Buffer.time (coinSource b) n = 15*n+3 := by
    change 15*n+2+1 = _
    omega
  have c := Buffer.contract (signLayout b e) start fit
  rw [cost] at c
  exact c

omit [DecidableEq V] in
theorem sign_cell {r p w : ℕ} {wide : 2^1 < 2^w} {a : Fin 6 ↪ Fin r} {x y : Data r}
    (e : V ≃ Fin (Fintype.card V)) (t : Tape V b (confidence b b))
    (h : Buffer.Prefix ⟨.word,w,1,wide⟩ a p x (signCount b (Fintype.card V))
      ((signLayout b e).symm t) y)
    (i j l v) : y.mem (p+(signAddr e i j l v).val) = .inl (t i j l v).toNat := by
  let k := signAddr e i j l v
  have value := sign_value e ((signLayout b e).symm t) i j l v
  rw [Equiv.apply_symm_apply] at value
  exact (h.cells k k.isLt).trans (congrArg Sum.inl value)

variable [DecidableEq E] (G : Network V E)

def Installed (e : V ≃ Fin (Fintype.card V)) (H : ℕ) (mem : ℕ → ℕ ⊕ ℝ) (y : Exit 6) :=
  let n := signCount G.autoBits (Fintype.card V)
  y.1 = .inl n ∧ (∀ u : ℕ, n ≤ u → y.2.mem u = mem u) ∧
  ∃ t : G.Sample, G.Certificate H t ∧ ∀ i j r v,
    y.2.mem (signAddr e i j r v).val = .inl (t i j r v).toNat

theorem sampled_online (e : V ≃ Fin (Fintype.card V)) (H : ℕ) (mem : ℕ → ℕ ⊕ ℝ) :
    let b := G.autoBits
    let n := signCount b (Fintype.card V)
    let s := coinSource b
    let x := (0,coinStart n mem)
    let z := Online.run (step s coinProgram) (15*n+3) x
    Workspace s coinProgram x (15*n+3) (15*n+3+9) ∧
    OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ n ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (G.Installed e H mem y))) ≤
      1/2^b := by
  have c := G.normalized_input.coin_contract e mem
  apply c.coins (G.Certificate H) _ (G.sampled_certificate H)
  rintro t y ⟨out,h⟩ ok
  refine ⟨out,fun u hu => h.frame u (.inr (by simpa using hu)),t,ok,?_⟩
  intro i j r v
  simpa only [zero_add] using sign_cell e t h i j r v

end GraphAlgorithms.Congestion.Network
