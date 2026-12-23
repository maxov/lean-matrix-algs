module
public import Algorithms.Machine.RAM.Clock

/-! A fuel-limited interpreter that retains the memory at halt. Reading
a slice describes the result externally and adds no RAM instructions. -/
@[expose] public section
namespace RAMLib.Clock
open Cslib.GenericRAM
variable {M : Model} {r fuel n : ℕ} {k : M.Config} {p : Program M r} {s t : State M r}

def finish (k : M.Config) (p : Program M r) : ℕ → State M r → Option (M.Value × Data M r)
  | 0,_ => none
  | j+1,s =>
    match step k p s with
    | .fault => none
    | .halt v => some (v,s.data)
    | .next u => finish k p j u

theorem finish_eq {v : M.Value} (path : Runs k p s t n) (halt : step k p t = .halt v)
    (room : n+1 ≤ fuel) : finish k p fuel s = some (v,t.data) := by
  induction path using Relation.RelatesInSteps.head_induction_on generalizing fuel with
  | hrefl =>
    cases fuel with
    | zero => omega
    | succ j => simp [finish,halt]
  | hhead h _ ih =>
    cases fuel with
    | zero => omega
    | succ j =>
      rw [finish,show step k p _ = .next _ from h]
      exact ih (by omega)

def readSlice (k : M.Config) (p : Program M r) (fuel : ℕ) (s : State M r) (len : ℕ)
    (addr : M.Address = ℕ := by rfl) : Option (List M.Value) := do
  let (v,d) ← finish k p fuel s
  let a ← M.address k v
  return List.ofFn (fun i : Fin len => d.mem (cast addr.symm (cast addr a + i.val)))

theorem readSlice_eq {out : List M.Value} {addr : M.Address = ℕ}
    (h : ExecutesSlice k p s out n addr) (room : n ≤ fuel) :
    readSlice k p fuel s out.length addr = some out := by
  obtain ⟨t,j,v,ptr,path,halt,rfl,atPtr,mem,_⟩ := h
  simp [readSlice,finish_eq path halt room,atPtr]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn]
  exact mem i hj

end RAMLib.Clock
