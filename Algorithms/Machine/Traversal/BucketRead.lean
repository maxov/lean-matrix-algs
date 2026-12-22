module
public import Algorithms.Machine.Record.Basic
public import Algorithms.Machine.Traversal.BucketTable

/-! Read a nonempty bucket and retain both write addresses so the caller can pop or decrease the weight. -/
@[expose] public section
namespace RAMLib.Algebraic.BucketTable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi : ℕ} {s t : Data (model K less) r} {α β : Type}
    {dir : α → ℕ} {slot label : β → ℕ} {weight : β → K} {q : Buckets α β}
    {v : α} {i : β} {xs : List β} {d : K} {next : β → Option β}

variable {ptr one value link tag cost : Fin r}

def fetch (ptr one value link tag cost : Fin r) : Code (model K less) r :=
  .seq (.op (.load value ptr)) <| .seq (Record.read value one [link,tag]) (.op (.load cost value))

theorem Holds.fetch (h : Holds s dir slot label weight q next) (space : Space w lo hi dir slot)
    (head : q v = i::xs) (addr : s.regs ptr = .inl (dir v)) (inc : s.regs one = .inl 1)
    (nd : [one,value,link,tag,cost].Nodup) (fit : label i < 2^w) :
    ∃ t, Exec w (BucketTable.fetch ptr one value link tag cost) s t 6 ∧
      t.regs value = .inl (valueAt slot i) ∧ t.regs link = .inl (addressOf slot (next i)) ∧
      t.regs tag = .inl (label i) ∧ t.regs cost = .inr (weight i) ∧
      Frame {value,link,tag,cost} ∅ s t := by
  have cell : s.mem (dir v) = .inl (slot i) := by rw [h.heads v,front,head]; rfl
  have bound := (space.nodes i).2.trans space.fit
  have load := exec_read (dst := value) addr cell ((space.rows v).2.trans space.fit)
    (by simp [admissible]; omega)
  let m := s.set value (.inl (slot i))
  have packed : Record.Packed m (slot i) [.inl (addressOf slot (next i)),.inl (label i)] :=
    ⟨h.links i,h.tags i,trivial⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or] at nd
  obtain ⟨u,read,last,vals,keep,mem⟩ := Record.read_spec [link,tag]
    (show m.regs value = .inl (slot i) by simp [m,Data.set])
    (show m.regs one = .inl 1 by simp [m,Data.set,nd.1.1,inc]) nd.1.1
    (by simp [nd]) (by simp [nd]) (by simp [nd]) bound rfl packed
    (by simp [Record.Valid,admissible,space.bound,fit])
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at vals
  have field := exec_read (dst := cost) (v := .inr (weight i)) last
    ((congrFun mem _).trans (h.values i)) bound rfl
  refine ⟨_,load.seq (read.seq field),?_,?_,?_,by simp [Data.set],?_,fun j _ => congrFun mem j⟩
  · simpa [Data.set,nd,valueAt] using last
  · simp [Data.set,nd,vals.1]
  · simp [Data.set,nd,vals.2.1]
  intro j hj
  simp at hj
  simp [Data.set,hj,keep j hj.1 (by simp [hj]),m]

end RAMLib.Algebraic.BucketTable
