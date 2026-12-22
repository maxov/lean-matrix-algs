module
public import Algorithms.Machine.RAM.Prefix
public import Mathlib.Data.List.Nodup

/-! Call a smaller fixed-register program on the caller's memory.
The argument list copies selected caller registers into local registers.
Repeated source registers are allowed and all caller registers survive. -/
@[expose] public section
namespace RAMLib.Registers
open Cslib.GenericRAM
variable {M : Model} {r n : ℕ} {k : M.Config} {s : Data M (r+n)}
    {args : List (Fin r × Fin n)} {body : Code M r} {cost : ℕ}

def localReg (n : ℕ) : Fin r ↪ Fin (r+n) :=
  initial (Nat.le_add_right r n)

def saved (r : ℕ) (i : Fin n) : Fin (r+n) := Fin.natAdd r i

theorem separate (i : Fin r) (j : Fin n) : localReg n i ≠ saved r j := by
  intro h
  have : i.val = r+j.val := congrArg Fin.val h
  omega

def bank (s : Data M (r+n)) (i : Fin n) := s.regs (saved r i)

def pass : List (Fin r × Fin n) → Code M (r+n)
  | [] => .skip
  | (i,j)::xs => .seq (.op (.copy (localReg n i) (saved r j))) (pass xs)

def invokeWith (args : List (Fin r × Fin n)) (body : Code M r) : Code M (r+n) :=
  .seq (pass args) (rename (localReg n) body)

def Valid (k : M.Config) (s : Data M (r+n)) := ∀ j, M.validMove k (bank s j) = true

theorem pass_spec (valid : Valid k s) (nd : (args.map Prod.fst).Nodup) :
    ∃ t, Exec k (pass args) s t args.length ∧ bank t = bank s ∧ t.mem = s.mem ∧
      (∀ i, i ∉ args.map Prod.fst → t.regs (localReg n i) = s.regs (localReg n i)) ∧
      args.map (fun a => t.regs (localReg n a.1)) = args.map (fun a => bank s a.2) := by
  induction args generalizing s with
  | nil => exact ⟨s,.skip,rfl,rfl,fun _ _ => rfl,rfl⟩
  | cons a xs ih =>
    rcases a with ⟨i,j⟩
    simp only [List.map_cons,List.nodup_cons] at nd
    let u := s.set (localReg n i) (bank s j)
    have cp : Exec k (.op (.copy (localReg n i) (saved r j))) s u 1 := by
      apply Cslib.Program.Exec.op
      change (Op.copy (M := M) (localReg n i) (saved r j)).eval k s = _
      have v := valid j
      unfold bank at v
      simp [Op.eval,Data.move,u,bank,v]
    have keep : bank u = bank s := by
      funext a
      exact Function.update_of_ne (separate i a).symm _ _
    obtain ⟨t,run,regs,mem,rest,out⟩ := ih (s := u) (by rwa [Valid,keep]) nd.2
    rw [keep] at out
    rw [List.length_cons,Nat.add_comm xs.length]
    refine ⟨t,cp.seq run,regs.trans keep,mem,?_,?_⟩
    · intro l ne
      simp only [List.map_cons,List.mem_cons,not_or] at ne
      exact (rest l ne.2).trans (Function.update_of_ne ((localReg n).injective.ne ne.1) _ _)
    simp only [List.map_cons,rest _ nd.1,out]
    rw [show u.regs (localReg n i) = bank s j from Function.update_self ..]

theorem invokeWith_spec {P : Data M r → Prop} (valid : Valid k s)
    (nd : (args.map Prod.fst).Nodup)
    (call : ∀ d : Data M r, d.mem = s.mem →
      args.map (fun a => d.regs a.1) = args.map (fun a => bank s a.2) →
      ∃ e, ExecWithin k body d e cost ∧ P e) :
    ∃ t, ExecWithin k (invokeWith args body) s t (args.length+cost) ∧
      bank t = bank s ∧ P (view (localReg n) t) := by
  obtain ⟨d,prep,regs,mem,_,vals⟩ := pass_spec valid nd
  obtain ⟨e,run,out⟩ := call (view (localReg n) d) mem vals
  obtain ⟨t,exec,eq,keep⟩ := invokeWithin (Nat.le_add_right r n) run
  refine ⟨t,prep.within.seq exec,?_,?_⟩
  · exact funext fun j => (keep (saved r j) (Nat.le_add_right ..)).trans (congrFun regs j)
  change P (view (initial (Nat.le_add_right r n)) t)
  rwa [eq]

end RAMLib.Registers
