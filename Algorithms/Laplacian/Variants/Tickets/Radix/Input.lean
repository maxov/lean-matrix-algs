import Algorithms.Laplacian.Variants.Tickets.Radix.Build
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Input

/-! Encode each edge ticket by its leading word and exact fractional part.
Pivot tickets retain their field representation. The digit arrays depend
only on the supplied tape and its dimensions. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Radix
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open Laplacian (problem prepare prepare_cells prepTime)
noncomputable section
variable {N M n m r w p : ℕ} {s : D} (G : Graph n m) (u : LapTape n m r)

def heads (v : Fin N → Fin M → Ticket) : Cells :=
  List.ofFn fun i : Fin (N*M) => .inl (digit M (Function.uncurry v (finProdFinEquiv.symm i)))

@[simp] theorem heads_length (v : Fin N → Fin M → Ticket) : (heads v).length = N*M :=
  List.length_ofFn

theorem head_at {v : Fin N → Fin M → Ticket} (h : OutputsSlice s.mem p (heads v))
    (i : Fin N) (j : Fin M) :
    s.mem (p+i.val*M+j.val) = .inl (digit M (v i j)) := by
  let l := finProdFinEquiv (i,j)
  have eq : p+i.val*M+j.val = p+l.val := by
    change _ = p+(j.val+M*i.val)
    rw [mul_comm i.val]; omega
  rw [eq,h l.val (by simp)]
  simp only [heads,List.getElem_ofFn,Fin.eta,l,Equiv.symm_apply_apply,Function.uncurry]

def reals {d : ℕ} (v : Vec d) : Cells := List.ofFn fun i => .inr (v i)

theorem real_at {d : ℕ} {v : Vec d} (h : OutputsSlice s.mem p (reals v)) :
    Holds s p v := by
  intro i
  rw [h i.val (by simp [reals])]
  simp [reals]

def request (b : Vec n) (bits : ℕ) : Cells :=
  (((G.cells ++ (.inl n :: List.replicate n (.inl 0))) ++
    vectorEnc.encode (List.ofFn b)) ++ [.inl bits]) ++
      (.inl r :: .inl (n+1) :: (heads u.u ++ (heads u.v ++ reals (tickets (low u)))))

def input := request G u 0 0

theorem prepare_spec (b : Vec n) (bits : ℕ) (fit : (arena (problem G b bits) r).high < 2^w) :
    let a := problem G b bits
    ∃ t, Exec w Laplacian.prepare (MatrixAlgorithms.initial (request G u b bits)) t (prepTime n) ∧
      t.regs 0 = .inl 0 ∧ OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      t.mem (Refinement.cache a) = .inl r ∧ Loaded (layout a r) (low u) t ∧
      Digits (layout a r) u t := by
  let a := problem G b bits
  let B := (n+1)*((m+n)*r)
  have size : (arena a r).tickets = COO.width m+n+1+n+1+1+1 := rfl
  have space := (arena a r).layout
  change (arena a r).high < 2^w at fit
  let rest : Cells := .inl r :: .inl (n+1) :: (heads u.u ++ (heads u.v ++ reals (tickets (low u))))
  let s := MatrixAlgorithms.initial (request G u b bits)
  have h : OutputsSlice s.mem 0 (request G u b bits) := initial_slice _
  unfold request at h
  rw [List.append_assoc,List.append_assoc] at h
  obtain ⟨t,run,z,out⟩ := prepare_cells G rfl h (by omega : COO.width m+n < 2^w)
  rw [← List.append_assoc,← List.append_assoc] at out
  obtain ⟨sys,suffix⟩ := MatrixAlgorithms.split (l := Refinement.enc.encode a) (r := rest) out
  rw [Refinement.size,zero_add] at suffix
  obtain ⟨count,cells⟩ := outputsSlice_cons.mp suffix
  obtain ⟨left,more⟩ := MatrixAlgorithms.split (outputsSlice_cons.mp cells).2
  obtain ⟨right,last⟩ := MatrixAlgorithms.split more
  rw [heads_length] at right
  rw [heads_length,heads_length] at last
  let x := layout a r
  have off : x.tickets = Refinement.cache a+B+B+1+1 := rfl
  have leftAddr : x.u = x.tickets+(n+1) := rfl
  have rightAddr : x.v = x.u+B := rfl
  refine ⟨_,run,z,sys,count,loaded ?_,?_,?_,?_⟩
  · rw [show (layout a r).tickets = Refinement.cache a+1+1+B+B from off.trans (by omega)]
    exact real_at last
  · change B+B+(n+1) ≤ x.u
    omega
  · intro i j
    change t.mem (x.u - (B+B+(n+1)) + _ + _) = _
    rw [show x.u - (B+B+(n+1)) = Refinement.cache a+1+1 by omega]
    exact head_at left i j
  intro i j
  change t.mem (x.v - (B+B+(n+1)) + _ + _) = _
  rw [show x.v - (B+B+(n+1)) = Refinement.cache a+1+1+B by omega]
  exact head_at right i j

end
end GraphAlgorithms.Elim.Incidence.Machine.Radix
