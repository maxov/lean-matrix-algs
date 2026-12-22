import Algorithms.Laplacian.Factor.Storage.Builder

/-! One length-prefixed vector suffices for the real tickets. Matrix rows
are consecutive so the sampler can use each selected prefix in place. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s t : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

variable {N : ℕ} {x : Arena N M}

def tickets (z : Supply N M) : Vec (N+(N*M+N*M)) :=
  Fin.append (fun i => (z.pick i).val) (Fin.append
    (Dense.flat (fun i j => (z.u i j).val)) (Dense.flat (fun i j => (z.v i j).val)))

theorem tickets_injective : Function.Injective (tickets (N := N) (M := M)) := by
  intro y z h
  have pick : y.pick = z.pick := by
    funext i
    apply Subtype.ext
    simpa [tickets] using congrFun h (i.castAdd (N*M+N*M))
  have u : y.u = z.u := by
    funext i j
    apply Subtype.ext
    simpa only [tickets,Fin.append_left,Fin.append_right,Dense.flat_apply] using
      congrFun h (Fin.natAdd N ((finProdFinEquiv (i,j)).castAdd (N*M)))
  have v : y.v = z.v := by
    funext i j
    apply Subtype.ext
    simpa only [tickets,Fin.append_left,Fin.append_right,Dense.flat_apply] using
      congrFun h (Fin.natAdd N (Fin.natAdd (N*M) (finProdFinEquiv (i,j))))
  cases y; cases z; congr

theorem loaded {z : Supply N M} (data : Holds s x.tickets (tickets z)) : Loaded x z s := by
  constructor
  · intro i
    simpa [tickets] using data (i.castAdd (N*M+N*M))
  · have hu : Holds s x.u (Dense.flat (fun i j => (z.u i j).val)) := by
      intro i
      simpa [tickets,Arena.u,add_assoc] using data (Fin.natAdd N (i.castAdd (N*M)))
    intro i j
    rw [show x.u+i.val*M+j.val = x.u+(j.val+M*i.val) by rw [Nat.mul_comm i.val M]; omega]
    exact Dense.cell hu i j
  have hv : Holds s x.v (Dense.flat (fun i j => (z.v i j).val)) := by
    intro i
    simpa only [tickets,Fin.append_right,Fin.val_natAdd,Arena.v,Arena.u,add_assoc] using data (Fin.natAdd N (Fin.natAdd (N*M) i))
  intro i j
  rw [show x.v+i.val*M+j.val = x.v+(j.val+M*i.val) by rw [Nat.mul_comm i.val M]; omega]
  exact Dense.cell hv i j

structure Request extends Problem where
  r : ℕ
  pos : ∀ i, 0 < x i
  positive : 0 < r
  supply : Supply (n+1) ((m+n)*r)

def enc : ValueEncoding real Request :=
  (encProd Refinement.enc (encProd encWord vectorEnc)).comap
    (fun a => (a.toProblem,a.r,List.ofFn (tickets a.supply))) (by
      rintro ⟨a,r,_,_,s⟩ ⟨b,k,_,_,t⟩ h
      obtain ⟨rfl,h⟩ := Prod.mk.inj h
      obtain ⟨rfl,eq⟩ := Prod.mk.inj h
      rw [show s = t from tickets_injective (List.ofFn_injective eq)])

variable (b : Request)

def Request.trace (b : Request) := outcome b.G b.x b.pos b.positive b.supply

theorem input_length : (enc.encode b).length = (arena b.toProblem b.r).pool := by
  change (Refinement.enc.encode b.toProblem ++
    (.inl b.r :: vectorEnc.encode (List.ofFn (tickets b.supply)))).length = _
  rw [List.length_append,List.length_cons,vector_length,Refinement.size]
  unfold Arena.pool Arena.v Arena.u arena
  dsimp
  omega

theorem unpack (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (enc.encode b))
    (wide : b.r < 2^w) (fit : (arena b.toProblem b.r).high < 2^w) :
    Source b.toProblem b.r b.supply w s := by
  obtain ⟨input,rest⟩ := MatrixAlgorithms.split (l := Refinement.enc.encode b.toProblem)
    (r := .inl b.r :: vectorEnc.encode (List.ofFn (tickets b.supply))) data
  rw [Refinement.size,zero_add,outputsSlice_cons,vector_slice] at rest
  exact ⟨zero,input,rest.1,loaded rest.2.2,wide,fit⟩

end
end GraphAlgorithms.Elim.Incidence.Machine
