import Applications.Cut.Uniform.Score.Evaluate
import Algorithms.Matrix.Indexed.GatherScatter
import Algorithms.Matrix.Core.Copy

/-! The list may be in any order. The memory contains an edge list,
a vertex count, and a length-prefixed list of vertex indices. -/
namespace UniformCut.RAM
open GraphAlgorithms Sides MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

structure Listed where
  n : ℕ
  m : ℕ
  G : GraphAlgorithms.Graph n m
  side : Side ℝ (List.finRange n)

namespace Listed
variable (z : Listed) {w : ℕ} {s : D}

def target := Cut.membership z.G z.side.val.toFinset
def ids := indices z.side.val.get
def base := z.m*3+2
def scratch := z.base+z.n

theorem id_list : z.ids = z.side.val.map Fin.val := by
  simp [ids,indices,← List.map_ofFn,← Function.comp_def]

theorem small : z.side.val.length < z.n := by
  rw [← List.toFinset_card_of_nodup z.side.property.1]
  exact (valid z.side).2

def enc : ValueEncoding real Listed :=
  (encProd (encList EnergyInput.triple) (encProd encWord indexEnc)).comap
    (fun a => (a.target.edges,a.n,a.ids)) (by
      rintro ⟨n,m,G,S⟩ ⟨r,k,H,T⟩ h
      simp only [Prod.mk.injEq,id_list] at h
      obtain ⟨edges,rfl,hs⟩ := h
      have eq : S = T := Subtype.ext (List.map_injective_iff.mpr Fin.val_injective hs)
      subst T
      have hm : m = k := by
        simpa [EnergyInput.edges,target,Cut.membership] using congrArg List.length edges
      subst k
      have g := EnergyInput.injective (a₁ := Cut.membership G S.val.toFinset)
        (a₂ := Cut.membership H S.val.toFinset) (Prod.ext edges rfl)
      simp only [Cut.membership,EnergyInput.mk.injEq] at g
      rw [eq_of_heq g.2.2.1])

instance : RealEncodable Listed := ⟨enc⟩

def edges := (encList EnergyInput.triple).encode z.target.edges

theorem extent : z.edges.length = z.m*3+1 := z.target.extent

theorem layout : enc.encode z = z.edges ++ (.inl z.n :: indexEnc.encode z.ids) := rfl

theorem length : (enc.encode z).length = z.base+z.side.val.length+1 := by
  rw [layout,List.length_append,extent,List.length_cons,ids,index_length]
  unfold base
  omega

theorem target_length : z.target.cells.length = z.scratch := by
  rw [EnergyInput.size]
  simp only [target,Cut.membership,scratch,base]
  omega

theorem unpack (h : OutputsSlice s.mem 0 (enc.encode z)) :
    s.mem 0 = .inl z.m ∧ s.mem (z.m*3+1) = .inl z.n ∧ s.mem z.base = .inl z.side.val.length ∧
    Indices s (z.base+1) z.side.val.get ∧ OutputsSlice s.mem 0 z.edges := by
  rw [layout] at h
  obtain ⟨data,rest⟩ := MatrixAlgorithms.split h
  rw [zero_add,extent,outputsSlice_cons,ids,index_slice] at rest
  have num : s.mem 0 = .inl z.m := by
    unfold edges at data
    rw [encList_encode,outputsSlice_cons] at data
    simpa [EnergyInput.edges,target,Cut.membership] using data.1
  exact ⟨num,rest.1,rest.2.1,rest.2.2,data⟩

theorem packed (data : OutputsSlice s.mem 0 z.edges) (num : s.mem (z.m*3+1) = .inl z.n)
    (vec : Holds s z.base (Cut.indicator z.side.val.toFinset)) :
    OutputsSlice s.mem 0 z.target.cells := by
  apply joinSlices (r := vectorEnc.encode (List.ofFn (Cut.indicator z.side.val.toFinset))) data
  rw [zero_add,extent,vector_slice]
  exact ⟨num,vec⟩

end Listed
end
end UniformCut.RAM
