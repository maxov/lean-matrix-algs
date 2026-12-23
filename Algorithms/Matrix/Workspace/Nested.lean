import Algorithms.Matrix.Workspace.Load
import Computation.Record.Fold
import Computation.RAM.Iterations

/-! Nest a complete workspace in the first page of a larger one. Save
the caller's bank in the 64 header cells, load the smaller workspace's
bank from a resident page, then restore the original registers. This
keeps the callee's peak-space certificate and adds a constant cost. -/
noncomputable section
namespace MatrixAlgorithms.Workspace.Nested
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
variable {a b n B w p : ℕ} {s t : Machine} {i : Page} {args : ℕ → Cell}
  {body : Workspace.Program}

def save : Workspace.Program :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1)))
    (Record.emit 0 1 (List.ofFn (saved 24 (n := 64))))

def enter (i : Page) : Workspace.Program :=
  .seq save (.seq (.op (.copy 0 (saved 24 (slot i)))) Workspace.load)

def leave : Workspace.Program := .seq (.op (.const 0 (.word 0))) Workspace.load

def call (i : Page) (body : Workspace.Program) : Workspace.Program :=
  .seq (enter i) (.seq body leave)

theorem bank_valid (h : Ready w a s) : Record.Valid w (List.ofFn (get s)) := by
  intro v hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact h.valid j

theorem save_spec (h : Ready w a s) :
    ∃ d, Exec w save s d 130 ∧ Record.Packed d 0 (List.ofFn (get s)) ∧
      get d = get s ∧ ∀ j, 64 ≤ j → d.mem j = s.mem j := by
  let is := List.ofFn (saved 24 (n := 64))
  let m := (s.set 0 (.inl 0)).set 1 (.inl 1)
  have len : is.length = 64 := List.length_ofFn
  have hi := h.fit
  have eq : is.map m.regs = List.ofFn (get s) := by rw [List.map_ofFn]; rfl
  obtain ⟨t,go,_,data,regs,rest⟩ := Record.emit_spec is (s := m) (ptr := 0) (one := 1)
    (p := 0) rfl rfl (by decide) (by unfold is; decide) (by omega : 0+is.length < 2^w) eq (bank_valid h)
  rw [len] at go rest
  refine ⟨_,(exec_word (Nat.two_pow_pos w)).seq
    ((exec_word (by omega : 1 < 2^w)).seq go),data,?_,fun j hj => rest j (.inr (by simpa using hj))⟩
  funext j
  have z : saved 24 j ≠ 0 := (separate (0 : Fin 24) j).symm
  have o : saved 24 j ≠ 1 := (separate (1 : Fin 24) j).symm
  exact (regs (saved 24 j) z).trans ((Function.update_of_ne o _ _).trans (Function.update_of_ne z _ _))

theorem load_at {f : Slot → Cell} (ptr : s.regs 0 = .inl p) (room : p+64 < 2^w)
    (header : Record.Packed s p (List.ofFn f)) (ok : Record.Valid w (List.ofFn f)) :
    ∃ t, Exec w Workspace.load s t 129 ∧ get t = f ∧ t.mem = s.mem := by
  let is := List.ofFn (saved 24 (n := 64))
  have len : is.length = 64 := List.length_ofFn
  let d := s.set 1 (.inl 1)
  obtain ⟨t,run,_,vals,_,mem⟩ := Record.read_spec is (s := d) (ptr := 0) (one := 1)
    (p := p) ptr rfl (by decide) (by unfold is; decide) (by unfold is; decide)
    (by unfold is; decide) (by omega : p+is.length < 2^w)
    (by rw [len,List.length_ofFn]) (header.frame (fun _ _ _ => rfl)) ok
  rw [len] at run
  unfold is at vals
  rw [List.map_ofFn] at vals
  exact ⟨t,(exec_word (by omega : 1 < 2^w)).seq run,List.ofFn_injective vals,mem⟩

structure Inner (w a b : ℕ) (s : Machine) (i : Page) (args : ℕ → Cell) : Prop where
  ready : Ready w a s
  size : 32*b ≤ a
  bank : Packed a s i (List.ofFn (registers b args))
  valid : ∀ j, 34 ≤ j → j < 64 → admissible w (args j) = true

theorem Inner.enter_spec (h : Inner w a b s i args) :
    ∃ d, Exec w (enter i) s d 260 ∧ Ready w b d ∧ get d = registers b args ∧
      Record.Packed d 0 (List.ofFn (get s)) ∧ ∀ j, 64 ≤ j → d.mem j = s.mem j := by
  obtain ⟨m,push,data,reg,rest⟩ := save_spec h.ready
  have := h.ready.fit
  have := h.ready.room i
  have := h.size
  have size := h.bank.size
  rw [List.length_ofFn] at size
  have fit : 64+32*b < 2^w := by omega
  let l := m.set 0 (.inl (base a i))
  have ptr : m.regs (saved 24 (slot i)) = .inl (base a i) :=
    (congrFun reg _).trans (h.ready.ptr _)
  have cells : Record.Packed l (base a i) (List.ofFn (registers b args)) := by
    apply (Record.unpack (tail := []) _).1
    rw [List.append_nil]
    exact Record.keepSlice h.bank.data (fun j lo _ => rest j ((Nat.le_add_right 64 _).trans lo))
  have valid : Record.Valid w (List.ofFn (registers b args)) := by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact register_valid fit h.valid j
  obtain ⟨d,pop,eq,mem⟩ := load_at (s := l) (p := base a i) rfl (by omega) cells valid
  exact ⟨d,push.seq ((exec_copy ptr (by omega : base a i < 2^w)).seq pop),
    Ready.of_registers eq fit h.valid,eq,data.frame (fun j _ _ => congrFun mem j),
    fun j hj => (congrFun mem _).trans (rest j hj)⟩

/-- Only the header and page zero may change. The postcondition can
describe any data left in memory, including the caller's larger pages. -/
theorem Inner.call_spec (h : Inner w a b s i args) (P : (ℕ → Cell) → Prop)
    (run : ∀ d, Ready w b d → get d = registers b args → (∀ j, 64 ≤ j → d.mem j = s.mem j) →
      ∃ e, Clock.Checked w body d e n B ∧ P e.mem ∧
        (∀ j, j < 64 → e.mem j = d.mem j) ∧
        (∀ j, 64+32*b ≤ j → e.mem j = d.mem j)) :
    ∃ t, Clock.Checked w (call i body) s t (260+(n+130)) (260+(B+130)) ∧
      P t.mem ∧ get t = get s ∧ ∀ j, base a 1 ≤ j → t.mem j = s.mem j := by
  obtain ⟨d,go,ready,eq,data,rest⟩ := h.enter_spec
  obtain ⟨e,work,out,lo,hi⟩ := run d ready eq rest
  have := h.ready.fit
  have saved : Record.Packed (e.set 0 (.inl 0)) 0 (List.ofFn (get s)) :=
    data.frame (fun j _ hj => lo j (by simpa using hj))
  obtain ⟨t,pop,reg,mem⟩ := load_at (s := e.set 0 (.inl 0)) (p := 0) rfl (by omega)
    saved (bank_valid h.ready)
  have leaveRun : Exec w leave e t 130 := (exec_word (Nat.two_pow_pos w)).seq pop
  refine ⟨_,(work.append leaveRun).prepend go.within,by rw [mem]; exact out,reg,?_⟩
  intro j hj
  have := h.size
  simp [base] at hj
  exact (congrFun mem _).trans ((hi j (by omega)).trans (rest j (le_trans (Nat.le_add_right 64 a) hj)))

end MatrixAlgorithms.Workspace.Nested
