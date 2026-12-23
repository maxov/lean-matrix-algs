import Algorithms.Graph.Energy.Encode
import Algorithms.Graph.Sweep.FirstWork
import Algorithms.Machine.Algebraic.Spill.Slice
import Algorithms.Matrix.Vector.Readback

/-! Run the ordered sweep from resident graph and score columns. The
destination may alias an input column. Only the returned mask and the
private sweep region are modified. -/
noncomputable section
namespace GraphAlgorithms.Sweep
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w v r c a p h d : ℕ} {s : D} {G : Graph n m} {x : Vec n} {A : ℚ}

def prepare (n m r c a p h : ℕ) (A : ℚ) : Block :=
  rename (Registers.initial (by decide : 7 ≤ 24)) <|
    Record.Prefix.build (h+24) (.seq (EnergyInput.write n m r c a p) (Record.Prefix.rational A))

theorem prepare_spec (space : Space w n m) (room : h+24+2^w < 2^v)
    (hr : r+m ≤ h) (hc : c+m ≤ h) (ha : a+m ≤ h) (hp : p+n ≤ h)
    (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (weights : Holds s a G.weight) (values : Holds s p x) (A : ℚ) :
    ∃ t, ExecWithin v (prepare n m r c a p h A) s t (20*m+7*n+21) ∧
      OutputsSlice t.mem (h+24) (orderedEnc.encode (request G x,(A:ℝ))) ∧
      (∀ j, j < h ∨ h+24+2^w ≤ j → t.mem j = s.mem j) ∧
      ∀ i : Reg, 7 ≤ i.val → t.regs i = s.regs i := by
  have job := EnergyInput.write_spec (s := s) (u := request G x) (lo := h+24)
    (r := r) (c := c) (a := a) (p := p) room (Nat.le_add_right ..)
    (by exact hr.trans (Nat.le_add_right ..)) (by exact hc.trans (Nat.le_add_right ..))
    (by exact ha.trans (Nat.le_add_right ..)) (by exact hp.trans (Nat.le_add_right ..))
    rows cols weights values
  have len : ((request G x).cells ++ [Sum.inr (A:ℝ)]).length ≤ 2^w := by
    rw [List.length_append,EnergyInput.size]
    have lim := space.2
    unfold vertices out scores at lim
    change m*3+1+(n+1)+1 ≤ _
    omega
  obtain ⟨u,go,out,fr⟩ := Record.Prefix.build_spec
    (job.seq (Record.Prefix.rational_spec room A)) (by omega) (Nat.add_le_add_left len _) room
  obtain ⟨t,run,eq,keep⟩ := invokeWithin (x := s) (by decide : 7 ≤ 24) go
  subst u
  exact ⟨t,run.mono (by change 20*m+7*n+16+3+2 ≤ _; omega),out,fun j hj => fr j (by omega),keep⟩

def resident (n m r c a p h d : ℕ) (A : ℚ) : Block :=
  .seq (prepare n m r c a p h A) <|
    .seq (rename (Registers.initial (by decide : 6 ≤ 24)) (Spill.runSlice h ordered 19))
      (rename (Registers.initial (by decide : 15 ≤ 24)) (Readback.copy n d))

def residentTime (n m : ℕ) := 20*m+7*n+21+(10*orderedTime n m+6+(7*n+7))

theorem resident_size (n m r c a p h d : ℕ) (A : ℚ) :
    (resident n m r c a p h d A).size = (resident 0 0 0 0 0 0 0 0 0).size := by
  simp only [resident,prepare,Record.Prefix.build,Record.Prefix.rational,Registers.size,
    Spill.runSlice,Spill.runAt,Cslib.Program.Code.size]
  rfl

theorem resident_spec (pos : 0 < n) (space : Space w n m) (room : h+24+2^w < 2^v)
    (hr : r+m ≤ h) (hc : c+m ≤ h) (ha : a+m ≤ h) (hp : p+n ≤ h) (hd : d+n ≤ h)
    (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (weights : Holds s a G.weight) (values : Holds s p x) (A : ℚ) :
    ∃ t, ExecWithin v (resident n m r c a p h d A) s t (residentTime n m) ∧
      (∃ (π : Order n) (j : ℕ), Monotone (x ∘ π) ∧ First G x π A (n-1) j ∧
        Holds t d (Cut.indicator (side π j))) ∧
      (∀ j, (j < h ∨ h+24+2^w ≤ j) → (j < d ∨ d+n ≤ j) → t.mem j = s.mem j) ∧
      ∀ i : Reg, 15 ≤ i.val → t.regs i = s.regs i := by
  obtain ⟨u,init,data,fr,k1⟩ := prepare_spec (G := G) space room hr hc ha hp rows cols weights values A
  let y : D := Spill.state 24 h u.mem
  obtain ⟨z,go,π,j,sort,first,ans⟩ := ordered_spec (s := y) (G := G) (x := x) (A := (A:ℝ))
    pos space (by intro i hi; simp only [y,Spill.state,zero_add]; exact data i hi)
  obtain ⟨b,run,out,range,rest⟩ := Spill.runSlice_spec
    (s := view (Registers.initial (by decide : 6 ≤ 24)) u) room.le go ans
  obtain ⟨e,call,eq,k2⟩ := invokeWithin (x := u) (by decide : 6 ≤ 24) run
  subst b
  obtain ⟨l,ptr,_,_,vec,_⟩ := out
  obtain ⟨le,hi⟩ := range l ptr
  rw [vector_length] at hi
  have stored := (vector_slice (s := e)).mp vec
  obtain ⟨f,copy,res,_,_,same⟩ := Readback.copy_spec
    (s := view (Registers.initial (by decide : 15 ≤ 24)) e) (j := l) (p := d)
    (y := Cut.indicator (side π j)) ptr stored.2 (by omega) (by omega : l+(n+2) ≤ 2^v)
  obtain ⟨t,put,eq,k3⟩ := invoke (x := e) (by decide : 15 ≤ 24) copy
  subst f
  exact ⟨t,init.seq (call.seq put.within),⟨π,j,sort,first,res⟩,fun i hi hd =>
    (same i hd).trans ((rest i hi).trans (fr i hi)),fun i hi =>
    (k3 i hi).trans ((k2 i (by omega)).trans (k1 i (by omega)))⟩

end GraphAlgorithms.Sweep
