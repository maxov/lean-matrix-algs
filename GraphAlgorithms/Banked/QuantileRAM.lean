import GraphAlgorithms.Banked.QuantileSearch

/-! A single finite extended program computes a batch of weighted and
uniform indices from two exact unit-interval tape blocks. -/
namespace GraphAlgorithms.Quantile
open RealRAM
noncomputable section

def bank (b : Bool) : ℕ := if b then 15 else 14
def body (b : Bool) : Extended 1 :=
  search b ;; .storeNat (bank b) idx (.load 12 (.lit 0))
def phase (b : Bool) := scan b ;; Code.forRange count (body b)
def program := phase false ;; phase true
def time (n : ℕ) := 18 + n * (58 + 62 * height n)
def answer (a : Input) : Output := ⟨a.n,a.pairs⟩

variable {a : Input} {b : Bool} {s : Memory}

def Done (a : Input) (b : Bool) (k : ℕ) (s : Memory) :=
  ∀ i : Fin a.n, i.val < k → s.nat (bank b) i = (a.pick b i).val

theorem phase_spec (b : Bool) (hs : inputs.holds a s) :
    let r := run (phase b) emptyEnv s
    Done a b a.n r.value ∧ r.usage.steps ≤ 9 + a.n * (29 + 31 * height a.n) ∧
      r.usage.peakNat ≤ peak a.n := by
  let z := run (scan b) emptyEnv s
  obtain ⟨tab,tm,pk⟩ := scan_spec a b s hs
  let I (i : ℕ) (t : Memory) := Table a b t ∧ Done a b i t
  have init : count.read emptyEnv z.value = a.n ∧ count.peak emptyEnv z.value ≤ peak a.n ∧
      I 0 z.value := by
    refine ⟨tab.size,?_,tab,fun j hj => by omega⟩
    change max 0 (max 8 (z.value.nat 8 0)) ≤ _
    have h : z.value.nat 8 0 = a.n := tab.size
    rw [h]; unfold peak; omega
  have step (i : ℕ) (hi : i < a.n) (t : Memory) (ht : I i t) :
      let r := run (body b) (push i emptyEnv) t
      I (i+1) r.value ∧ r.usage.steps ≤ 12 + height a.n * 31 + 4 ∧
        r.usage.peakNat ≤ peak a.n := by
    let j : Fin a.n := ⟨i,hi⟩
    let u := run (search b) (push i emptyEnv) t
    obtain ⟨out,st,peakSearch⟩ := search_spec j ht.1
    have fr : Frame (search b).writes t u.value := Code.frame _ _ _
    have eq (x : ℕ) : u.value.scalar x = t.scalar x := fr.scalar x (by
      simp [search,bisect,Code.writes,Region.union])
    have hdr : u.value.nat 8 = t.nat 8 := fr.nat 8 (by
      simp [search,bisect,Code.writes,Region.union])
    have tb : Table a b u.value :=
      ⟨by rw [hdr,ht.1.size],by rw [hdr,ht.1.depth],
        fun l => by rw [eq,ht.1.tickets l],fun l hl => by rw [eq,ht.1.cumulative l hl]⟩
    have saved : u.value.nat (bank b) = t.nat (bank b) := fr.nat _ (by
      cases b <;> simp [search,bisect,Code.writes,Region.union,bank])
    change I (i+1) (u.value.writeNat (bank b) i (u.value.nat 12 0)) ∧
      u.usage.steps + 4 ≤ _ ∧ max u.usage.peakNat (max (max i (max 0 (max 12 (u.value.nat 12 0)))) (bank b)) ≤ _
    have val : u.value.nat 12 0 = (a.pick b j).val := out
    rw [val]
    refine ⟨⟨tb.write _ _ _ (by cases b <;> decide),?_⟩,Nat.add_le_add_right st _,
      max_le peakSearch ?_⟩
    · intro l hl
      simp only [Memory.writeNat,Function.update_self,Function.update_apply]
      by_cases h : l.val = i
      · rw [ite_eq_left h,show l = j from Fin.ext h]
      rw [ite_eq_right h,saved,ht.2 l (by omega)]
    · have lim := (a.pick b j).isLt
      have bk : bank b ≤ 15 := by cases b <;> decide
      unfold peak; omega
  obtain ⟨⟨_,done⟩,loop,loopPk⟩ := Triple.measuredLoop (body b) emptyEnv z.value count a.n
    (12 + height a.n * 31 + 4) (peak a.n) I init step
  refine ⟨done,?_,max_le pk loopPk⟩
  apply (Nat.add_le_add tm loop).trans
  change 6 + a.n*11 + (3 + a.n*(12 + height a.n * 31 + 4 + 2)) ≤ _
  exact le_of_eq (by ring)

theorem measured (a : Input) (s : Memory) (h : inputs.holds a s) :
    let r := run program emptyEnv s
    outputs.holds (answer a) r.value ∧ r.usage.steps ≤ time a.n ∧ r.usage.peakNat ≤ peak a.n := by
  let t := (run (phase false) emptyEnv s).value
  have f : Frame (phase false).writes s t := Code.frame _ _ _
  have hdr := f.nat 8 (by simp [phase,scan,scanBody,body,search,bisect,bank,Code.writes,
    Region.union,scalarBank])
  have keep (i : ℕ) (ne : i ≠ 12) : t.scalar i = s.scalar i :=
    f.scalar i (by simp [phase,scan,scanBody,body,search,bisect,Code.writes,Region.union,scalarBank,ne])
  have ht : inputs.holds a t :=
    ⟨by rw [hdr,h.1],by rw [hdr,h.2.1],fun i => by rw [keep 9 (by decide),h.2.2.1 i],
     fun i => by rw [keep 10 (by decide),h.2.2.2.1 i],fun i => by rw [keep 11 (by decide),h.2.2.2.2 i]⟩
  obtain ⟨l,tl,pl⟩ := phase_spec false h
  obtain ⟨r,tr,pr⟩ := phase_spec true ht
  have g := (phase true).frame emptyEnv t
  have left := g.nat 14 (by
    simp [phase,scan,scanBody,body,search,bisect,bank,Code.writes,Region.union,scalarBank])
  have metaEq := g.nat 8 (by
    simp [phase,scan,scanBody,body,search,bisect,bank,Code.writes,Region.union,scalarBank])
  refine ⟨⟨(congrFun metaEq 0).trans ht.1, fun i => ⟨(congrFun left i).trans (l i i.isLt),
    r i i.isLt⟩⟩,?_,max_le pl pr⟩
  apply (Nat.add_le_add tl tr).trans
  exact le_of_eq (by unfold time; ring)

def algorithm : Algorithm inputs outputs (GraphOf answer) (fun a => time a.n) program.writes true :=
  ⟨program, fun a s hs => ⟨⟨program.frame _ _,_,rfl,(measured a s hs).1⟩,(measured a s hs).2.1⟩⟩

theorem complexity (L : Filter Input) :
    ComputableInO inputs outputs (GraphOf answer) L (fun a => 1+a.n*(1+height a.n)) true := by
  apply algorithm.computable.bigO L _ 62
  intro a
  unfold time
  simp only [Nat.mul_add,Nat.mul_one]
  nlinarith

end
end GraphAlgorithms.Quantile
