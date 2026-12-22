module
public import Algorithms.Machine.Record.Entry
public import Algorithms.Machine.Record.Writer

/-! Write a mixed record from a static template and runtime parameters.
The cursor advances by the number of entries. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {ι : Type*} {r w : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {less : K → K → Option Bool} {s : Data (model K less) r}

namespace Template
variable [CharZero K] {v : ι → ℕ} {u : Template ι r} {p b : ℕ}

def write (u : Template ι r) : List (Entry ι) → Code (model K less) r
  | [] => .skip
  | e::es => .seq (.seq (e.compute u) (emit u.ptr u.one [u.acc])) (write u es)

def Fixed (u : Template ι r) (s t : Data (model K less) r) :=
  ∀ j, j ∉ [u.ptr,u.acc,u.tmp] → t.regs j = s.regs j

private theorem writes (es : List (Entry ι)) (one : s.regs u.one = .inl 1)
    (input : ∀ i, s.regs (u.src i) = .inl (v i)) (fit : ∀ i, v i < 2^w)
    (valid : Valid w (es.map (Entry.value K v))) (price : ∀ e ∈ es, e.cost+2 ≤ b) :
    Writer w u.ptr 0 (2^w-1) (u.Fixed s) (u.write es) (es.map (Entry.value K v)) (es.length*b) := by
  induction es with
  | nil =>
    intro p d _ _ h cur
    exact ⟨d,⟨0,by simp,.skip⟩,h,cur,by simp [OutputsSlice],fun _ _ => rfl⟩
  | cons e es ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,write]
    have ok := valid _ (List.mem_cons_self ..)
    refine Writer.seq (xs := [e.value K v]) ?_
      (ih (fun x hx => valid x (.tail _ hx)) (fun a ha => price a (.tail _ ha)))
    intro p d _ room inv cur
    have nd := u.distinct
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨t,run,out,fr⟩ := e.compute_spec (s := d) u v
      (fun i => (inv _ (u.free i)).trans (input i)) fit ok
    obtain ⟨z,go,endAt,data,regs,mem⟩ := emit_spec (w := w) [u.acc] (s := t) (ptr := u.ptr) (one := u.one)
      (vs := [e.value K v]) ((fr.reg _ (by simp [nd])).trans cur)
      ((fr.reg _ (by simp [nd])).trans ((inv _ (by simp [nd,Ne.symm nd.1.1])).trans one))
      (Ne.symm nd.1.1) (by simp [nd]) (by simp at room ⊢; omega)
      (by simp [out]) (by simpa [Valid] using ok)
    rw [fr.mem_eq] at mem
    refine ⟨z,⟨_,price e (.head _),run.seq go⟩,?_,endAt,data.slice,mem⟩
    intro j hj
    have keep := inv j hj
    simp only [List.mem_cons,not_or] at hj
    exact (regs j hj.1).trans ((fr.reg j (by simp [hj])).trans keep)

theorem write_spec (es : List (Entry ι)) (cur : s.regs u.ptr = .inl p) (one : s.regs u.one = .inl 1)
    (input : ∀ i, s.regs (u.src i) = .inl (v i)) (fit : ∀ i, v i < 2^w)
    (valid : Valid w (es.map (Entry.value K v))) (price : ∀ e ∈ es, e.cost+2 ≤ b)
    (room : p+es.length < 2^w) :
    ∃ t, ExecWithin w (u.write es) s t (es.length*b) ∧ u.Fixed s t ∧
      t.regs u.ptr = .inl (p+es.length) ∧ OutputsSlice t.mem p (es.map (Entry.value K v)) ∧
      ∀ j, j < p ∨ p+es.length ≤ j → t.mem j = s.mem j := by
  simpa only [List.length_map] using writes es one input fit valid price
    p s (Nat.zero_le _) (by rw [List.length_map]; omega) (fun _ _ => rfl) cur

end Template
end RAMLib.Algebraic.Record
