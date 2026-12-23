import Algorithms.Matrix.Core.Memory
import Computation.Memory.Peak
import Computation.RAM.Loop

/-!
# Running an iterative vector solver through halt

Setup has a bounded one-off cost. The body can call operators with varying
prices. At pass boundaries only the answer and at most three temporary
vectors change. For partial passes the instruction bound controls space.
-/
noncomputable section
namespace MatrixAlgorithms.VectorLoop
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

variable (price : ℕ → ℕ) (k setup : ℕ)

/-- Includes the successful guard and back edge for each pass, the final
test and one halt. -/
def total := setup + ((∑ i ∈ Finset.range k, (price i + 2))+2)+1

theorem total_le {T : ℕ} (bound : ∀ i < k, price i ≤ T) :
    total price k setup ≤ setup + 3 + k*(T+2) := by
  have sum : (∑ i ∈ Finset.range k, (price i + 2)) ≤ k*(T+2) := by
    conv_rhs => rw [← Finset.card_range k, ← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    exact fun i hi => Nat.add_le_add_right (bound i (Finset.mem_range.mp hi)) _
  unfold total
  omega

def peak (n setup T : ℕ) := setup + (4*n + (T+2))

theorem run {r n w : ℕ} [NeZero r] (input : Cells) (output : Vec n)
    (base last : ℕ) (scratch : last ≤ base + 3*n)
    (init body : Code real r) (test : Cond real r) (I : ℕ → ℕ → Data real r → Prop)
    (pc : (.seq init (.loop test body) : Code real r).size < 2^w)
    (start : ∃ s, ExecWithin w init
      (State.initList (M := real) (.inl 0) input).data s setup ∧ I 0 w s)
    (guard : ∀ i u y, i ≤ k → I i u y → test.eval u y = some (decide (i < k)))
    (step : ∀ i u y, i < k → I i u y → ∃ t, ExecWithin u body y t (price i) ∧
      I (i+1) u t ∧ Frame (M := real) Set.univ (Set.Ico 1 (1+n) ∪ Set.Ico base last) y t)
    (finish : ∀ t, I k w t → t.regs 0 = .inl 0 ∧
      slice 0 vectorEnc w (List.ofFn output) t) :
    (∃ j, ExecutesSlice w (Code.program (M := real) (.seq init (.loop test body)) 0)
        (.initList (.inl 0) input) (vectorEnc.encode (List.ofFn output)) j ∧
        j ≤ total price k setup) ∧
    ∀ T, (∀ i < k, price i ≤ T) → ∀ fuel,
      Clock.Space w (Code.program (M := real) (.seq init (.loop test body)) 0) fuel
        (.initList (.inl 0) input) (peak n setup T) := by
  obtain ⟨s,⟨d,ld,ex⟩,h⟩ := start
  obtain ⟨t,⟨j,le,run⟩,out,_⟩ :=
    Realizes.foldRange (c := test) (body := body) (m := k)
      (fun i u (_ : Unit) => I i u) (fun _ _ => ()) (fun i _ => price i)
      (fun i u _ y => guard i u y)
      (fun i lt u _ y => step i u y lt)
      (F := Frame (M := real) Set.univ (Set.Ico 1 (1+n) ∪ Set.Ico base last)) Frame.refl
      (fun _ _ _ f g => f.trans g) w () s h
  obtain ⟨zero,result⟩ := finish t out
  have full := ex.seq run
  refine ⟨⟨_,result.halt full pc,Nat.add_le_add_right (Nat.add_le_add ld le) _⟩,?_⟩
  intro T bound
  let W := Finset.Ico 1 (1+n) ∪ Finset.Ico base last
  have size : W.card ≤ 4*n := by
    apply (Finset.card_union_le ..).trans
    simp
    omega
  have done (y) (hy : I k w y) : test.eval w y = some false :=
    (guard k w y le_rfl hy).trans (by simp)
  have next (i : ℕ) (hi : i < k) (y) (hy : I i w y) :
      test.eval w y = some true ∧ ∃ a m, m ≤ T ∧ Exec w body y a m ∧
        I (i+1) w a ∧ Frame Set.univ (↑W) y a := by
    obtain ⟨a,⟨m,le,exec⟩,post,fr⟩ := step i w y hi hy
    exact ⟨(guard i w y hi.le hy).trans (by simp [hi]),
      a,m,le.trans (bound i hi),exec,post,by simpa [W] using fr⟩
  obtain ⟨_,_,proof,_,safe⟩ := Clock.loop W (fun i => I i w) h done next
  rw [(proof.unique run).2] at safe
  have small : Clock.Local w (.loop test body) s j (setup-d+4*n+(T+2)) := by
    intro pre post i hi y runs
    obtain ⟨U,card,f⟩ := safe pre post i hi y runs
    exact ⟨U,by omega,f⟩
  rw [show peak n setup T = d + (setup-d+4*n+(T+2)) by unfold peak; omega]
  exact (Clock.Local.seq ex small).finish full 0 (fun j hj => decide_eq_true (hj.trans_lt pc))
    (by rw [zero]; exact decide_eq_true (Nat.two_pow_pos w))

end MatrixAlgorithms.VectorLoop
