import Algorithms.Matrix.Indexed.BoundaryBoot

/-! Compute all boundary totals in one execution, with a single copy of the edge list and a single accumulator shared across the levels. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Boundary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n p q r w : ℕ} {s t : D} {owner : Fin m → Option (Fin n)} {d : Option (Fin n) → ℝ}

variable {es : List (Edge m)} {ls : List (Fin m → Option (Fin n))}

def program : Block := .seq boot batch

def output (es : List (Edge m)) (ls : List (Fin m → Option (Fin n))) : Vec n :=
  fun i => ls.foldl (update es) 0 (some i)

theorem output_eq (es : List (Edge m)) (ls : List (Fin m → Option (Fin n))) (i : Fin n) :
    output es ls i = (ls.map (fun o => (es.map (fun e =>
      COO.Layered.charge (o e.src) (o e.dst) e.weight i)).sum)).sum := by
  suffices ∀ d : Option (Fin n) → ℝ, ls.foldl (update es) d (some i) =
      d (some i) + (ls.map (fun o => (es.map (fun e =>
        COO.Layered.charge (o e.src) (o e.dst) e.weight i)).sum)).sum by
    simpa [output] using this 0
  induction ls with
  | nil => simp
  | cons l ls ih =>
    intro d
    rw [List.foldl_cons,ih,update_eq,List.map_cons,List.sum_cons,add_assoc]

theorem output_perm {ks : List (Fin m → Option (Fin n))} (h : ls.Perm ks) (es : List (Edge m)) :
    output es ls = output es ks := by
  funext i
  rw [output_eq,output_eq]
  exact (h.map _).sum_eq

theorem cells_valid (size : m < 2^w) (es : List (Edge m)) : Record.Valid w (cells es) := by
  intro x h
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp h
  exact valid size e x he

theorem labels_valid (size : n < 2^w) (ls : List (Fin m → Option (Fin n))) :
    Record.Valid w (ls.flatMap labels) := by
  intro x h
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hl with a|a
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp a
    exact decide_eq_true ((key_le (l i)).trans_lt size)
  rw [List.mem_singleton.mp a]
  exact decide_eq_true (Nat.two_pow_pos w)

theorem fits (size : m+1 < 2^w) (fit : limit es ls < 2^w) : InputFits w (input es ls) := by
  have lo : first n es ≤ limit es ls := Nat.le_add_right ..
  have mid : start n ≤ first n es := Nat.le_add_right ..
  have small : n < start n := by unfold start; omega
  refine ⟨(input_length es ls).trans_le fit.le,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · have hdr : Record.Valid w (header es ls) := by
      simp [Record.Valid,header,admissible,size,fit,mid.trans_lt (lo.trans_lt fit),lo.trans_lt fit]
    exact hdr x h
  rcases List.mem_cons.mp h with rfl|h
  · exact decide_eq_true (by omega : n < 2^w)
  rcases List.mem_append.mp h with h|h
  · rw [(List.mem_replicate.mp h).2]
    rfl
  rcases List.mem_append.mp h with h|h
  · exact cells_valid (by omega : m < 2^w) es x h
  exact labels_valid (by omega : n < 2^w) ls x h

theorem run (wide : 8 ≤ w) (size : m+1 < 2^w) (fit : limit es ls < 2^w) :
    ExecutesSlice w (program.program 18) (.initList (.inl 0) (input es ls))
      (vectorEnc.encode (List.ofFn (output es ls))) (15+ls.length*(es.length*22+6)) := by
  obtain ⟨u,init,h,ret,len,src⟩ := boot_spec rfl (initial_slice (input es ls)) size fit
  obtain ⟨t,pass,k,e,f⟩ := batch_spec h src rfl
  have bound : 4+n < 2^w := by rw [limit_eq] at fit; omega
  have out : Holds t 5 (output es ls) := fun i => k (some i)
  have full := (vector_result (e.trans ret) bound ((f 4 (by omega)).trans len) out).halt
    (init.seq pass) (lt_of_lt_of_le (by decide : program.size < 2^8)
      (Nat.pow_le_pow_right (by decide) wide))
  convert full using 1 <;> first | rfl | omega

end MatrixAlgorithms.Indexed.Boundary
