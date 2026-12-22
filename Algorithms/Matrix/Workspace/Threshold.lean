import Algorithms.Matrix.Order.Price
import Algorithms.Matrix.Workspace.Fraction

/-! Select the dual variable on a resident pair of inputs. Only a scratch page and one scalar result slot change. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

variable {v l₀ u₀ : ℝ}

def threshold (p q r : Slot) (i j k : Page) (dest : Slot) : Program :=
  scalar [(0,32),(1,33),(2,p),(7,slot i),(4,slot j),(17,slot j),(18,q),(21,r),(22,slot k)]
    Tournament.findPrice 19 dest

theorem threshold_spec (h : Ready w a s) (len : get s p = .inl n) (budget : get s q = .inr v)
    (zero : get s r = .inr 0) (keys : Stored a s i x) (mass : Stored a s j y)
    (pos : 0 < v) (nn : ∀ l, 0 ≤ y l) (ik : i < k) (jk : j < k)
    (size : 4*n+1 ≤ a) (dest : Slot) :
    ∃ u, ExecWithin w (threshold p q r i j k dest) s (put u dest (Tournament.price x y v))
      (9+Tournament.priceTime n+1) ∧ Changed a s u k := by
  have wide := h.fit
  have safe := h.room k
  have := apart a ik
  have := apart a jk
  have := keys.size
  obtain ⟨u,run,regs,mem⟩ := scalar_spec (b := Tournament.priceTime n)
    (args := [(0,32),(1,33),(2,p),(7,slot i),(4,slot j),(17,slot j),(18,q),(21,r),(22,slot k)])
    (body := Tournament.findPrice) (src := 19) (v := Tournament.price x y v)
    h dest (by simp only [List.map_cons,List.map_nil]; decide)
    (fun mem => ∀ l, l < base a k ∨ base a k+a ≤ l → mem l = s.mem l) (by
      intro d mem setup
      simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr,h.zero] at setup
      obtain ⟨z,o,num,left,right,baseAt,target,nil,out,_⟩ := setup
      obtain ⟨t,run,res,fr⟩ := Tournament.findPrice_spec (w := w) (x := x) (d := y)
        ⟨o,num.trans len⟩ z left right baseAt (target.trans budget) (nil.trans zero) out
        (by omega) (by omega) (by omega) (by omega)
        (fun l => (congrFun mem _).trans (keys.data l))
        (fun l => (congrFun mem _).trans (mass.data l)) nn pos
      exact ⟨t,run,res,fun l hl => (fr _ (by omega)).trans (congrFun mem _)⟩)
  exact ⟨u,run,regs,mem⟩

def tieRate (p q r dest : Slot) : Program :=
  scalar [(7,p),(8,q),(9,r)] divideTies 8 dest

theorem tieRate_spec (h : Ready w a s) (budget : get s p = .inr v)
    (lo : get s q = .inr l₀) (hi : get s r = .inr u₀) (le : l₀ ≤ v) (dest : Slot) :
    ∃ u, ExecWithin w (tieRate p q r dest) s (put u dest (fraction v l₀ u₀)) 8 ∧
      get u = get s ∧ u.mem = s.mem := by
  apply scalar_spec (b := 4) h dest (by simp only [List.map_cons,List.map_nil]; decide)
    (fun mem => mem = s.mem)
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at setup
  obtain ⟨b,l,u,_⟩ := setup
  obtain ⟨t,run,out,same⟩ := divideTies_spec (w := w) (b.trans budget) (l.trans lo) (u.trans hi) le
  exact ⟨t,run,out,same.trans mem⟩

end
end MatrixAlgorithms.Workspace
