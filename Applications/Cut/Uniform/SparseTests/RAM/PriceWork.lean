import Applications.Cut.Uniform.SparseTests.RAM.Price
import Applications.Cut.Uniform.Game.Theory.Metered

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

structure Request where
  n : ℕ
  m : ℕ
  z : ℕ
  a : Stream n m z
  x : Vec n

def enc : ValueEncoding real Request :=
  (encProd vectorEnc (encProd encWord (encProd vectorEnc (encProd indexEnc indexEnc)))).comap
    (fun a => (List.ofFn a.x,a.n,List.ofFn a.a.u,indices a.a.row,indices a.a.col)) (by
      rintro ⟨n,m,z,⟨r,c,u⟩,x⟩ ⟨n',m',z',⟨r',c',u'⟩,x'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hx,rfl,hu,hr,hc⟩ := h
      have hm : m = m' := by simpa using congrArg List.length hu
      have hz : z = z' := by simpa [indices] using congrArg List.length hr
      subst m' z'
      have er : r = r' := funext fun i => Fin.ext (congrFun (List.ofFn_injective hr) i)
      have ec : c = c' := funext fun i => Fin.ext (congrFun (List.ofFn_injective hc) i)
      rw [List.ofFn_injective hx,List.ofFn_injective hu,er,ec])

def Request.size (b : Request) := b.n+b.m+b.z
def Request.price (b : Request) := List.ofFn (b.a.price b.x)

theorem price_time : Realizes price (fun w b s => s.regs 0 = .inl 0 ∧
    OutputsSlice s.mem 0 (enc.encode b) ∧ last (b.n+1) b.n b.m b.z+1+b.m < 2^w)
    (slice 21 vectorEnc) Request.price (fun b => 4*b.n+13*b.m+48*b.z+55)
    (fun s t => t.regs 0 = s.regs 0) := by
  rintro w b s ⟨zero,input,fit⟩
  obtain ⟨t,run,out⟩ := price_spec (a := b.a) (x := b.x) zero input fit
  exact ⟨_,run.within,out,Frame.saved run.within 0 (by decide)⟩

theorem price_work : UniformComputableInOLogWord enc vectorEnc Request.price Request.size (· + 1) := by
  apply price_time.work (k := 8) (c := 56) (by decide) (by decide) (by decide)
  · intro b w hw _
    have fit := (space_of_width hw).2
    unfold Request.size at fit
    exact ⟨rfl,initial_slice _,by unfold last dest cols rows; omega⟩
  · intro b; unfold Request.size; omega

open CutCertificate
variable {q : ℕ} (xs : List ((Fin m ⊕ Fin q) × Fin m)) (u : Vec m)

def stream : Stream (m+q) m xs.length :=
  ⟨finSumFinEquiv ∘ Prod.fst ∘ xs.get,Prod.snd ∘ xs.get,u⟩

def pack (x : Fin m ⊕ Fin q → ℝ) : Vec (m+q) := x ∘ finSumFinEquiv.symm

theorem cap_eq (i : Fin m ⊕ Fin q) :
    (stream xs u).cap (finSumFinEquiv i) = (capacities xs u).1 i := by
  rw [capacities,scatter_spec,total_get]
  simp [Stream.cap,scattered,stream]

theorem coeff_eq (j : Fin xs.length) :
    (stream xs u).tests.value j = coefficient (capacities xs u).1 u (xs.get j) := by
  change (if (finSumFinEquiv (xs.get j).1).val < m then 1
    else u (xs.get j).2 / (stream xs u).cap (finSumFinEquiv (xs.get j).1)) = _
  rw [cap_eq]
  unfold coefficient
  cases (xs.get j).1 <;> simp [div_eq_mul_inv,mul_comm]

theorem price_eq (x : Fin m ⊕ Fin q → ℝ) :
    (stream xs u).price (pack x) =
      (Metered.pricePass xs (capacities xs u).1 u (RealCut.uniform (List.finRange m)) x).1 := by
  funext e
  simp only [Stream.price,mix,COO.mul_apply,Metered.pricePass,RealCut.uniform,List.length_finRange,
    prices,scatter_spec,total_get,COO.swap,coeff_eq]
  simp [Stream.tests,stream,pack,mul_comm,coefficient]

theorem price_run (x : Fin m ⊕ Fin q → ℝ)
    (hw : Cslib.WordRAM.logWidth 8 (m+q+m+xs.length) ≤ w) :
    ExecutesSlice (M := real) w (price.program 21)
      (.initList (.inl 0) (vectorEnc.encode (List.ofFn (pack x)) ++ (stream xs u).raw))
      (vectorEnc.encode (List.ofFn
        (Metered.pricePass xs (capacities xs u).1 u (RealCut.uniform (List.finRange m)) x).1))
      (4*(m+q)+13*m+48*xs.length+56) := by
  rw [← price_eq]
  obtain ⟨wide,fit⟩ := space_of_width hw
  obtain ⟨t,run,out⟩ := price_spec (a := stream xs u) (x := pack x) (s := initial _)
    rfl (initial_slice _) (by unfold last dest cols rows; omega :
      last (m+q+1) (m+q) m xs.length+1+m < 2^w)
  exact out.halt run ((by decide : price.size < 2^8).trans_le (Nat.pow_le_pow_right (by decide) wide))

end
end UniformCut.SparseTests.RAM
