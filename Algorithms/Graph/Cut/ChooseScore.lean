import Algorithms.Graph.Cut.Call
import Algorithms.Machine.Memory.Scratch

/-! Expansion with total division, retaining both candidate vectors
and all registers from 12 up for the comparison. -/
namespace GraphAlgorithms.Cut
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p : ℕ} {s t : D} {G : Graph n m} {S F : Finset (Fin n)}

def ratio : Block :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 2 (.word 0))) <|
  .seq tally <| .seq normalize (checkedDiv 4 7 8)

theorem ratio_spec (wide : 6 ≤ w) (stored : OutputsSlice s.mem 0 (membership G S).cells)
    (fit : (membership G S).cells.length ≤ 2^w) :
    ∃ t, ExecWithin w ratio s t (17*m+6*n+25) ∧ t.regs 4 = .inr (expansion G S) ∧
      t.regs 1 = .inl n ∧ t.regs 3 = .inl 1 ∧ t.regs 6 = .inl (m*3+2) ∧
      Frame {i | i.val < 12} ∅ s t := by
  have first := exec_word (s := s) (dst := 0) (Nat.two_pow_pos w)
  have second := exec_word (s := s.set 0 (.inl 0)) (dst := 2) (Nat.two_pow_pos w)
  obtain ⟨d,run,h⟩ := tally_spec G S (s := (s.set 0 (.inl 0)).set 2 (.inl 0))
    ⟨wide,fit,rfl,rfl,stored⟩
  rw [EnergyInput.size] at fit
  simp only [membership] at fit
  obtain ⟨e,norm,ans,_⟩ := normalize_spec h (by omega : n < 2^w)
  obtain ⟨t,div,val,_,_⟩ := checkedDiv_spec (flag := 8) w ans.cap ans.bal (by decide) (by decide)
  have all : ExecWithin w ratio s t (17*m+6*n+25) :=
    (first.within.seq (second.within.seq (run.seq (norm.seq div).within))).mono (by omega)
  have pass : Exec w (.seq normalize (checkedDiv 4 7 8)) d t 8 := norm.seq div
  have f := Frame.scratch pass.within {4,7,8} (by decide)
  exact ⟨_,all,val,(f.reg 1 (by decide)).trans h.len,(f.reg 3 (by decide)).trans h.one,
    (f.reg 6 (by decide)).trans h.base,Frame.scratch all _ (by decide)⟩

theorem indicator_injective : Function.Injective (indicator (n := n)) := by
  intro S F eq
  ext i
  have h := congrFun eq i
  by_cases hi : i ∈ S <;> by_cases hj : i ∈ F <;> simp_all [indicator]

structure Contest where
  n : ℕ
  m : ℕ
  graph : Graph n m
  candidate : Finset (Fin n)
  fallback : Finset (Fin n)

def contestEnc : ValueEncoding real Contest :=
  (encProd (EnergyInput.raw.comap EnergyInput.pack EnergyInput.injective) vectorEnc).comap
    (fun a => (membership a.graph a.candidate,List.ofFn (indicator a.fallback))) (by
      rintro ⟨n,m,G,S,F⟩ ⟨n',m',G',S',F'⟩ e
      simp only [Prod.mk.injEq,membership,EnergyInput.mk.injEq] at e
      obtain ⟨⟨rfl,rfl,g,v⟩,f⟩ := e
      cases eq_of_heq g
      rw [indicator_injective (eq_of_heq v),indicator_injective (List.ofFn_injective f)])

end
end GraphAlgorithms.Cut
