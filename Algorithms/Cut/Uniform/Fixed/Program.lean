import Algorithms.Cut.Uniform.Fixed.Stages
import Algorithms.Graph.Incidence.Dimensions
import Algorithms.Machine.Randomness.Online.Simulation.Terminal
import Mathlib.Tactic.FinCases

/-! Link the two compiled blocks. Only the graph encoding is present
at entry. The first three registers above the original 25 hold m, n
and the measured scale. -/
noncomputable section
namespace UniformCut.RAM.Fixed
open GraphAlgorithms MatrixAlgorithms RAMLib Work
open RAMLib.Parameters (Linked Word time width)
open GraphAlgorithms.Congestion.Network
open RAMLib.Online
open Family (Dimensions)
open Online.Flat
open Cslib.GenericRAM.Algebraic
variable {r w : ℕ} {s : Online.Source}

structure Program (r : ℕ) where
  room : 28 ≤ r
  signs : Flat.Block r
  solve : Flat.Block r

namespace Program
variable (P : Program r)

include P in
theorem room25 : 25 ≤ r := le_trans (by decide) P.room

def key (i : Fin 25) : Fin r := Registers.initial P.room25 i
def slot (P : Program r) (i : Fin 3) : Fin r := ⟨25+i.val,by have := P.room; omega⟩

def read : CPU r := Edges.dimensions (P.slot 0) (P.slot 1) (P.slot 2)
def capture : CPU r := .op (.copy (P.slot 2) (P.key 24))

def code : Flat.Block r :=
  .seq (.cpu P.read) (.seq P.signs (.seq (.cpu P.capture) P.solve))

def out := P.key 8
def list := P.code.program P.out

def Compiled (k : ℕ) := ∀ d : Dimensions, ∀ s : Online.Source, width d.n k ≤ s.width →
  Sim s (Linked front d P.room25) (before d.n) P.signs (time d.n k) (time d.n k) ∧
  Sim s (Linked full d P.room25) (after d.n d.m d.b) P.solve (time d.n k) (time d.n k)

theorem exists_compiled : ∃ r k, ∃ P : Program r, P.Compiled k := by
  obtain ⟨i,hi⟩ := before_uniform
  obtain ⟨j,hj⟩ := after_uniform
  let k := max i j
  let r := 29+k
  obtain ⟨a,ha⟩ := hi.mono (le_max_left i j) r (by unfold r k; omega)
  obtain ⟨c,hc⟩ := hj.mono (le_max_right i j) r (by unfold r k; omega)
  exact ⟨r,k,⟨by unfold r; omega,a,c⟩,fun d s wide => ⟨ha d s wide,hc d s wide⟩⟩

def start (r : ℕ) (xs : Cells) : Data r :=
  (Cslib.GenericRAM.State.initList (M := real) (.inl 0) xs).data

theorem read_spec (d : Dimensions) (G : GraphAlgorithms.Graph d.n d.m)
    (room : COO.width d.m+d.n < 2^w) :
    ∃ t, Cslib.GenericRAM.Exec w P.read (start r G.network.rawCells) t 7 ∧
      Linked front d P.room25 (start25 G.network.rawCells) t := by
  let u := start r G.network.rawCells
  obtain ⟨t,ex,m,n,h⟩ := Edges.dimensions_spec ⟨_,_,G.network.indexed⟩ (s := u)
    (m := P.slot 0) (n := P.slot 1) (tmp := P.slot 2)
    (by simp [slot,Fin.ext_iff]) (by simp [slot,Fin.ext_iff]) (by simp [slot,Fin.ext_iff])
    (initial_slice _) (by simpa only [Fintype.card_fin] using room : COO.width (Fintype.card (Fin d.m))+
      Fintype.card (Fin d.n) < 2^w)
  simp only [Fintype.card_fin] at m n
  refine ⟨t,ex,?_,?_⟩
  · have same : t.regs ∘ Registers.initial P.room25 = (start25 G.network.rawCells).regs := by
      funext i
      exact h.reg _ (by simp [Registers.initial,slot,Fin.ext_iff]; omega)
    unfold Registers.view
    rw [same,h.mem_eq]
    rfl
  intro i j eq
  fin_cases i
  · rw [show j = P.slot 0 from Fin.ext eq]; exact m
  · rw [show j = P.slot 1 from Fin.ext eq]; exact n

theorem capture_spec (d : Dimensions) {x : Data 25} {y : Data r}
    (rel : Linked front d P.room25 x y) (b : x.regs 24 = .inl d.b) (fit : d.b < 2^w) :
    ∃ z, Cslib.GenericRAM.Exec w P.capture y z 1 ∧ Linked full d P.room25 x z := by
  have val : y.regs (P.key 24) = .inl d.b := by rw [← rel.data] at b; exact b
  have ex := Algebraic.exec_copy (dst := P.slot 2) val fit
  have orig := rel.scratch (P.slot 2) le_rfl (.inl d.b)
  refine ⟨_,ex,orig.data,fun i j e => ?_⟩
  fin_cases i
  · exact orig.args 0 j e
  · exact orig.args 1 j e
  rw [show j = P.slot 2 from Fin.ext e]
  simp [Cslib.GenericRAM.Data.set,full]

end Program
end UniformCut.RAM.Fixed
