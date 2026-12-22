module
public import Algorithms.Machine.Traversal.BucketRead
public import Algorithms.Machine.Algebraic.Scan

/-! Follow a bucket chain while preserving its directory and nodes.
The step can inspect the node address and write outside the table.
The register-only specialization preserves all memory. -/
@[expose] public section
namespace RAMLib.Algebraic.BucketTable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi b : ℕ} {s : Data (model K less) r} {α β γ : Type}
    {dir : α → ℕ} {slot label : β → ℕ} {weight : β → K} {q : Buckets α β}
    {xs : List β} {next : β → Option β}

def fold (zero one value link tag cost : Fin r) (body : Code (model K less) r) : Code (model K less) r :=
  let read : Code (model K less) r :=
    .seq (.op (.copy value link)) (readNode one value link tag cost)
  .loop (belowLength zero link) (.seq read body)

theorem Holds.foldFrame (h : Holds s dir slot label weight q next)
    (space : Space w lo hi dir slot) (v : α)
    (zero one value link tag cost : Fin r) (body : Code (model K less) r)
    (nd : [one,value,link,tag,cost].Nodup) (fit : ∀ i, label i < 2^w)
    (f : γ → β → γ) (P : List β → γ → Data (model K less) r → Prop)
    (fixed : ∀ ys z d, P ys z d → d.regs zero = .inl 0 ∧ d.regs one = .inl 1)
    (stable : ∀ ys z d u, P ys z d → Frame {value,link,tag,cost} ∅ d u → P ys z u)
    (step : ∀ i ys z d, P (i::ys) z d → d.regs value = .inl (valueAt slot i) →
      d.regs tag = .inl (label i) → d.regs cost = .inr (weight i) →
      ∃ u, ExecWithin w body d u b ∧ P ys (f z i) u ∧ u.regs link = d.regs link ∧
        ∀ j, lo ≤ j → j < hi → u.mem j = d.mem j)
    {z : γ} (init : P xs z s) (chain : Buckets.Chain next xs)
    (cur : s.regs link = .inl (addressOf slot xs.head?)) :
    ∃ t, ExecWithin w (BucketTable.fold zero one value link tag cost body) s t
        (xs.length*(b+8)+2) ∧ P [] (xs.foldl f z) t ∧ t.regs link = .inl 0 := by
  induction xs generalizing z s with
  | nil =>
    have no := wordLt_eval (Nat.two_pow_pos w) (space.bound none) (fixed _ z s init).1 cur
    exact ⟨s,⟨2,by simp,.loop_exit (no.trans (by rfl))⟩,init,cur⟩
  | cons i xs ih =>
    have pos : 0 < slot i := (Nat.zero_le _).trans_lt (space.apart v i)
    have addr : s.regs link = .inl (slot i) := cur
    have yes := wordLt_eval (Nat.two_pow_pos w) (space.bound (some i)) (fixed _ z s init).1 addr
    have cp := exec_copy (dst := value) addr ((Nat.le_add_right _ 2).trans_lt
      ((space.nodes i).2.trans space.fit))
    let m := s.set value (.inl (slot i))
    have hm : Holds m dir slot label weight q next := h.keep space (fun _ _ _ => rfl)
    have keep : Frame {value,link,tag,cost} ∅ s m := (Frame.set ..).mono (by simp) (by rfl)
    obtain ⟨d,read,atNode,ptr,tg,c,fr⟩ := hm.readNode (i := i) (value := value) space
      (by simp [m,Data.set]) (fixed _ z m (stable _ z s m init keep)).2 nd (fit i)
    obtain ⟨u,run,post,save,mem⟩ := step i xs z d (stable _ _ _ _ init (keep.trans fr)) atNode tg c
    have hu : Holds u dir slot label weight q next := hm.keep space
      (fun j l r => (mem j l r).trans (congrFun fr.mem_eq j))
    rw [chain.1] at ptr
    obtain ⟨t,rest,out,last⟩ := ih hu post chain.2 (save.trans ptr)
    have guard : (belowLength zero link).eval w s = some true :=
      yes.trans (congrArg some (decide_eq_true pos))
    have go := Cslib.Program.ExecWithin.loop_iter guard ((cp.seq read).within.seq run) rest
    exact ⟨t,go.mono (by rw [List.length_cons,Nat.succ_mul]; omega),out,last⟩

theorem Holds.fold (h : Holds s dir slot label weight q next)
    (space : Space w lo hi dir slot) (v : α)
    (zero one value link tag cost : Fin r) (body : Code (model K less) r)
    (nd : [one,value,link,tag,cost].Nodup) (fit : ∀ i, label i < 2^w)
    (f : γ → β → γ) (P : γ → Data (model K less) r → Prop)
    (fixed : ∀ z d, P z d → d.regs zero = .inl 0 ∧ d.regs one = .inl 1)
    (stable : ∀ z d u, P z d → Frame {value,link,tag,cost} ∅ d u → P z u)
    (step : ∀ i z d, P z d → d.regs tag = .inl (label i) → d.regs cost = .inr (weight i) →
      ∃ u, ExecWithin w body d u b ∧ P (f z i) u ∧ u.regs link = d.regs link ∧ u.mem = d.mem)
    {z : γ} (init : P z s) (chain : Buckets.Chain next xs)
    (cur : s.regs link = .inl (addressOf slot xs.head?)) :
    ∃ t, ExecWithin w (BucketTable.fold zero one value link tag cost body) s t
        (xs.length*(b+8)+2) ∧ P (xs.foldl f z) t ∧ t.regs link = .inl 0 ∧ t.mem = s.mem := by
  let I (_ : List β) (y : γ) (d : Data (model K less) r) := P y d ∧ d.mem = s.mem
  obtain ⟨t,run,⟨out,mem⟩,last⟩ := h.foldFrame (b := b) space v zero one value link tag cost body
    nd fit f I (fun _ _ _ hz => fixed _ _ hz.1)
    (fun _ _ _ _ hz fr => ⟨stable _ _ _ hz.1 fr,fr.mem_eq.trans hz.2⟩) (by
      intro i _ y d hd _ tg c
      obtain ⟨u,go,post,save,keep⟩ := step i y d hd.1 tg c
      exact ⟨u,go,⟨post,keep.trans hd.2⟩,save,fun j _ _ => congrFun keep j⟩)
    (z := z) ⟨init,rfl⟩ chain cur
  exact ⟨t,run,out,last,mem⟩

end RAMLib.Algebraic.BucketTable
