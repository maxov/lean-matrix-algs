module
public import Algorithms.Machine.Traversal.BucketFold
public import Algorithms.Machine.Record.Build

/-! Append a variable-length record for each node of a bucket chain.
Only the output slice may change. The body can use the address of
the node to distinguish records with identical payloads. -/
@[expose] public section
namespace RAMLib.Algebraic.BucketTable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi b p : ℕ} {s : Data (model K less) r} {α β : Type}
    {dir : α → ℕ} {slot label : β → ℕ} {weight : β → K} {q : Buckets α β}
    {xs : List β} {next : β → Option β}

theorem Holds.transform (h : Holds s dir slot label weight q next)
    (space : Space w lo hi dir slot) (v : α)
    (zero one value link tag cost dst : Fin r) (body : Code (model K less) r)
    (nd : [one,value,link,tag,cost].Nodup) (free : dst ∉ ({value,link,tag,cost} : Set (Fin r)))
    (fit : ∀ i, label i < 2^w) (write : β → List (ℕ ⊕ K)) (I : Data (model K less) r → Prop)
    (fixed : ∀ d, I d → d.regs zero = .inl 0 ∧ d.regs one = .inl 1)
    (stable : ∀ d u, I d → Frame {value,link,tag,cost} ∅ d u → I u)
    (step : ∀ i ∈ xs, ∀ j d, I d → d.regs value = .inl (valueAt slot i) →
      d.regs tag = .inl (label i) → d.regs cost = .inr (weight i) →
      d.regs dst = .inl j → p ≤ j → j+(write i).length ≤ p+(xs.flatMap write).length →
      ∃ u, ExecWithin w body d u b ∧ I u ∧ u.regs link = d.regs link ∧
        u.regs dst = .inl (j+(write i).length) ∧ OutputsSlice u.mem j (write i) ∧
        ∀ k, k < j ∨ j+(write i).length ≤ k → u.mem k = d.mem k)
    (apart : hi ≤ p ∨ p+(xs.flatMap write).length ≤ lo)
    (init : I s) (chain : Buckets.Chain next xs)
    (cur : s.regs link = .inl (addressOf slot xs.head?)) (ptr : s.regs dst = .inl p) :
    ∃ t, ExecWithin w (BucketTable.fold zero one value link tag cost body) s t
        (xs.length*(b+8)+2) ∧ I t ∧ t.regs link = .inl 0 ∧
      t.regs dst = .inl (p+(xs.flatMap write).length) ∧ OutputsSlice t.mem p (xs.flatMap write) ∧
      ∀ k, k < p ∨ p+(xs.flatMap write).length ≤ k → t.mem k = s.mem k := by
  let P (ys : List β) (_ : Unit) (d : Data (model K less) r) :=
    I d ∧ ∃ zs, zs ++ ys = xs ∧ d.regs dst = .inl (p+(zs.flatMap write).length) ∧
      OutputsSlice d.mem p (zs.flatMap write) ∧
      ∀ k, k < p ∨ p+(zs.flatMap write).length ≤ k → d.mem k = s.mem k
  have start : P xs () s := ⟨init,[],rfl,ptr,by simp [OutputsSlice],fun _ _ => rfl⟩
  obtain ⟨t,run,⟨ok,zs,eq,out,data,fr⟩,last⟩ := h.foldFrame (z := ()) (b := b) space v zero one value
    link tag cost body nd fit (fun _ _ => ()) P (fun _ _ _ hd => fixed _ hd.1) (by
      rintro ys _ d u ⟨ok,zs,eq,pos,data,keep⟩ fr
      exact ⟨stable _ _ ok fr,zs,eq,(fr.reg _ free).trans pos,by rw [fr.mem_eq]; exact data,
        fun k hk => (congrFun fr.mem_eq k).trans (keep k hk)⟩) (by
      rintro i ys _ d ⟨ok,zs,eq,pos,data,keep⟩ atNode tg c
      have bound : p+(zs.flatMap write).length+(write i).length ≤ p+(xs.flatMap write).length := by
        rw [← eq,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
        omega
      obtain ⟨u,go,inv,link',dst',chunk,fr⟩ := step i (by rw [← eq]; simp) _ _ ok atNode tg c
        pos (by omega) bound
      refine ⟨u,go,⟨inv,zs ++ [i],by simp [eq],?_⟩,link',fun k l r => fr k (by omega)⟩
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.length_append,← Nat.add_assoc]
      exact ⟨dst',joinSlices (Record.keepSlice data (fun k _ hk => fr k (.inl hk))) chunk,
        fun k hk => (fr k (by omega)).trans (keep k (by omega))⟩) start chain cur
  rw [List.append_nil] at eq
  subst zs
  exact ⟨t,run,ok,last,out,data,fr⟩

end RAMLib.Algebraic.BucketTable
