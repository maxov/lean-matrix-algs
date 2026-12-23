import Applications.Cut.Nonuniform.Components.Mark

/-! Scan all ordered pairs, and repeat exactly as many times as vertices. -/
namespace SC.Scores.Component
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic SC.Component
open MatrixAlgorithms.Dense

variable {n w r : ℕ} {s d : State} {C D : Fin n → Fin n → ℚ} {S : Finset (Fin n)}

def propagate : Block :=
  .seq fetch (.seq touch (.op (.alu .wordAdd 10 ![10,1])))

def onePass : Block :=
  .seq (.op (.const 10 (.word 0))) (.loop (belowLength 10 7) propagate)

def passCost (n : ℕ) := 1+(n*n*(17+2)+2)

theorem pass_spec (h : Layout s w r C D) (a : ArrayAt s w r (indicator S)) :
    ∃ d, ExecWithin w onePass s d (passCost n) ∧ Layout d w r C D ∧
      ArrayAt d w r (indicator (pass C S (n*n))) := by
  have fit : n*n < 2^w := by have := h.cs.fit; omega
  let I (j : ℕ) (d : State) := Layout d w r C D ∧ d.regs 10 = .inl j ∧
    ArrayAt d w r (indicator (pass C S j))
  have init := exec_word (dst := 10) (s := s) (show 0 < 2^w by omega)
  have base : I 0 (s.set 10 (.inl 0)) :=
    ⟨h.keep init.within (by decide) (fun _ _ => rfl),rfl,⟨a.fit,a.cell⟩⟩
  have iter (j : ℕ) (d : State) (inv : I j d) (lt : j < n*n) :
      ∃ b, ExecWithin w propagate d b 17 ∧ I (j+1) b := by
    obtain ⟨lay,idx,arr⟩ := inv
    let i : Fin (n*n) := ⟨j,lt⟩
    obtain ⟨b,get,y,seen,xy,yx⟩ := fetch_spec lay arr i idx
    have fr := Frame.scratch get.within {11,12,13,14,15,16} (by decide)
    have data := lay.keep get.within (by decide) (fun i _ => congrFun fr.mem_eq i)
    obtain ⟨v,set,out,mem⟩ := touch_spec data (arr.keep fr.mem_eq) i.divNat i.modNat y seen xy yx
    have now := data.keep set (by decide) mem
    have bump := exec_wordAdd (dst := 10)
      ((Frame.saved set 10 (by decide)).trans ((fr.reg 10 (by decide)).trans idx)) now.one
      (show j+1 < 2^w by omega)
    refine ⟨_,get.within.seq (set.seq bump.within),
      now.keep bump.within (by decide) (fun _ _ => rfl),rfl,?_⟩
    rw [pass_step i]
    exact out.keep rfl
  obtain ⟨v,run,lay,_,out⟩ := scan 10 7 fit I (fun _ _ a => ⟨a.2.1,a.1.len⟩) base iter
  exact ⟨v,init.within.seq run,lay,out⟩

def flood : Block :=
  .seq (.op (.const 21 (.word 0))) (.loop (belowLength 21 2)
    (.seq onePass (.op (.alu .wordAdd 21 ![21,1]))))

def floodCost (n : ℕ) := 1+(n*(passCost n+1+2)+2)

theorem flood_spec (x : Fin n) (h : Layout s w r C D) (a : ArrayAt s w r (indicator {x})) :
    ∃ d, ExecWithin w flood s d (floodCost n) ∧ Layout d w r C D ∧
      ArrayAt d w r (indicator (capacityComponent C x)) := by
  have fit : n < 2^w := by have := h.room; omega
  let I (j : ℕ) (d : State) := Layout d w r C D ∧ d.regs 21 = .inl j ∧
    ArrayAt d w r (indicator (grow C x j))
  have init := exec_word (dst := 21) (s := s) (show 0 < 2^w by omega)
  have base : I 0 (s.set 21 (.inl 0)) :=
    ⟨h.keep init.within (by decide) (fun _ _ => rfl),rfl,⟨a.fit,a.cell⟩⟩
  have iter (j : ℕ) (d : State) (inv : I j d) (lt : j < n) :
      ∃ b, ExecWithin w (.seq onePass (.op (.alu .wordAdd 21 ![21,1]))) d b (passCost n+1) ∧
        I (j+1) b := by
    obtain ⟨lay,idx,arr⟩ := inv
    obtain ⟨v,run,live,out⟩ := pass_spec lay arr
    have bump := exec_wordAdd (dst := 21) ((Frame.saved run 21 (by decide)).trans idx) live.one
      (show j+1 < 2^w by omega)
    exact ⟨_,run.seq bump.within,live.keep bump.within (by decide) (fun _ _ => rfl),rfl,out.keep rfl⟩
  obtain ⟨v,run,lay,_,out⟩ := scan 21 2 fit I (fun _ _ a => ⟨a.2.1,a.1.size⟩) base iter
  rw [complete] at out
  exact ⟨v,init.within.seq run,lay,out⟩

end SC.Scores.Component
