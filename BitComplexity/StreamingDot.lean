import BitComplexity.BitMachine
import Mathlib.Tactic.Positivity

namespace BitComplexity.Bit

structure Pair where
  sx : Bool
  sy : Bool
  x : Bits
  y : Bits

def stream : List Pair → Stream
  | [] => []
  | a::s => .signs a.sx a.sy ::
    (a.x.reverse.map Symbol.digit ++ .sep :: (a.y.reverse.map Symbol.digit ++ .sep :: stream s))

def signed (s : Bool) (x : Bits) : ℤ := if s then -(value x : ℤ) else value x
def Pair.left (a : Pair) := signed a.sx a.x
def Pair.right (a : Pair) := signed a.sy a.y

def dot : List Pair → ℤ
  | [] => 0
  | a::s => a.left * a.right + dot s

def weight : List Pair → ℕ
  | [] => 0
  | a::s => value a.x * value a.y + weight s

def Fits (s : List Pair) (b : ℕ) := ∀ a ∈ s, a.x.length ≤ b ∧ a.y.length ≤ b

theorem weight_lt (s : List Pair) (b : ℕ) (h : Fits s b) :
    weight s < 2^(2*b + Nat.clog 2 (s.length+1)) := by
  have bound (s : List Pair) (g : Fits s b) : weight s ≤ s.length * 2^(2*b) := by
    induction s with
    | nil => simp [weight]
    | cons a s ih =>
      obtain ⟨hx,hy⟩ := g a (by simp)
      have bx := (size a.x).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
      have by' := (size a.y).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hy)
      have prod := Nat.mul_le_mul bx.le by'.le
      rw [← pow_add,← two_mul] at prod
      rw [weight,List.length_cons,Nat.succ_mul,add_comm (s.length * _)]
      exact Nat.add_le_add prod (ih (fun a ha => g a (by simp [ha])))
  rw [pow_add,mul_comm]
  exact (bound s h).trans_lt (Nat.mul_lt_mul_of_pos_right
    ((Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)) (Nat.two_pow_pos _))

theorem readX (s : Stream) (f : Bool) (u x a z : Bits) :
    Runs (.readX (u.map Symbol.digit ++ .sep::s) f x a z)
      (.readY s f (u.reverse ++ x) [] a z) (u.length+1) := by
  induction u generalizing x with
  | nil => exact Runs.one _
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ((ih (b::x)).first (x := .readX
      ((b::u).map Symbol.digit ++ .sep::s) f x a z)).mono (by simp; omega)

theorem readY (s : Stream) (f : Bool) (x u y a z : Bits) :
    Runs (.readY (u.map Symbol.digit ++ .sep::s) f x y a z)
      (.multiply s f x (u.reverse ++ y) a z) (u.length+1) := by
  induction u generalizing y with
  | nil => exact Runs.one _
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ((ih (b::y)).first (x := .readY
      ((b::u).map Symbol.digit ++ .sep::s) f x y a z)).mono (by simp; omega)

def cost (w : ℕ) := 8*(w+1)^2

theorem readPair (s : List Pair) (d : Pair) (p q : Bits) (w : ℕ)
    (len : d.x.length+d.y.length ≤ w) (hp : p.length ≤ w) (hq : q.length ≤ w)
    (fit : value p + value q + value d.x * value d.y < 2^w) :
    Runs (.ready (stream (d::s)) p q)
      (if d.sx ^^ d.sy then .ready (stream s) p (mac d.x d.y q)
        else .ready (stream s) (mac d.x d.y p) q) (cost w) := by
  have aux (f : Bool) (a z : Bits) (ha : a.length ≤ w)
      (le : value a + value d.x * value d.y < 2^w) :
      Runs (.readX (d.x.reverse.map Symbol.digit ++ .sep ::
          (d.y.reverse.map Symbol.digit ++ .sep :: stream s)) f [] a z)
        (finish (stream s) f (mac d.x d.y a) z) (cost w - 1) := by
    have r := readX (d.y.reverse.map Symbol.digit ++ .sep :: stream s) f d.x.reverse [] a z
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at r
    have l := r.seq (readY (stream s) f d.x d.y.reverse [] a z)
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at l
    apply (l.seq (multiply _ _ _ _ _ _ w len ha le)).mono
    have xw : d.x.length ≤ w := by omega
    have h := Nat.mul_le_mul_right (4*w+4) (Nat.succ_le_succ xw)
    unfold cost
    apply Nat.le_sub_of_add_le
    nlinarith
  rw [stream]
  apply (Runs.first (m := cost w - 1) (x := .ready _ p q) ?_).mono
  · unfold cost; have : 0 < (w+1)^2 := by positivity
    omega
  rw [step]
  split
  · exact aux true q p hq (by omega)
  · exact aux false p q hp (by omega)

def answer (p q : Bits) : ℤ := value p - (value q : ℤ)

theorem process (s : List Pair) (p q : Bits) (w b : ℕ) (h : Fits s b) (len : 2*b ≤ w)
    (hp : p.length ≤ w) (hq : q.length ≤ w) (fit : value p + value q + weight s < 2^w) :
    ∃ u v, Runs (.ready (stream s) p q) (.halt u v) (s.length*cost w+1) ∧
      answer u v = answer p q + dot s := by
  induction s generalizing p q with
  | nil => exact ⟨p,q,by simp only [List.length_nil,zero_mul,zero_add]; exact Runs.one _,by simp [dot]⟩
  | cons d s ih =>
    obtain ⟨hx,hy⟩ := h d (by simp)
    have l : d.x.length+d.y.length ≤ w := by omega
    have rest : Fits s b := fun a ha => h a (by simp [ha])
    rw [weight] at fit
    have head := readPair s d p q w l hp hq (by omega)
    rw [List.length_cons,Nat.succ_mul,add_comm (s.length*_),add_assoc,dot]
    split at head
    next e =>
      obtain ⟨u,v,path,out⟩ := ih p (mac d.x d.y q) rest hp
        (mac_width _ _ _ _ l hq (by omega)) (by rw [mac_value]; omega)
      refine ⟨u,v,head.seq path,?_⟩
      rw [out]
      cases ex : d.sx <;> cases ey : d.sy <;>
        simp [ex,ey,answer,Pair.left,Pair.right,signed,mac_value] at e ⊢ <;> ring
    next e =>
      obtain ⟨u,v,path,out⟩ := ih (mac d.x d.y p) q rest
        (mac_width _ _ _ _ l hp (by omega)) hq (by rw [mac_value]; omega)
      refine ⟨u,v,head.seq path,?_⟩
      rw [out]
      cases ex : d.sx <;> cases ey : d.sy <;>
        simp [ex,ey,answer,Pair.left,Pair.right,signed,mac_value] at e ⊢ <;> ring

def scale (n b : ℕ) := (n+1)*(b+Nat.clog 2 (n+2))^2

theorem streaming (s : List Pair) (b : ℕ) (h : Fits s b) :
    ∃ u v, Runs (.ready (stream s) [] []) (.halt u v) (73*scale s.length b) ∧
      answer u v = dot s := by
  let w := 2*b + Nat.clog 2 (s.length+1)
  obtain ⟨u,v,path,ans⟩ := process s [] [] w b h (by unfold w; omega)
    (Nat.zero_le _) (Nat.zero_le _) (by simpa [value,w] using weight_lt s b h)
  refine ⟨u,v,path.mono ?_,by simpa [answer,value] using ans⟩
  let m := b + Nat.clog 2 (s.length+2)
  have pos := Nat.clog_pos (by decide : 1 < 2) (show 2 ≤ s.length+2 by omega)
  have le := Nat.clog_mono_right 2 (show s.length+1 ≤ s.length+2 by omega)
  have hw : w+1 ≤ 3*m := by unfold w m; omega
  have bound := Nat.mul_le_mul_left s.length (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hw 2))
  have hm : 1 ≤ m^2 := by
    have : 0 < m := by unfold m; omega
    exact Nat.one_le_pow _ _ this
  change s.length*(8*(w+1)^2)+1 ≤ 73*((s.length+1)*m^2)
  ring_nf at bound ⊢
  omega

end BitComplexity.Bit
