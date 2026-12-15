module

public import KPZ.Matching.Outgoing

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {g l u v : ℝ} {x i j : ℤ} {m : Bool}

structure Middle (T : Scale) (y : Input) where
  x : ℤ
  a : ℤ
  p : List Move
  q : List Move
  k : ℕ
  left : Segment (read y (-T.gate) 0) x p
  right : Segment (read y 0 T.gate) a q
  edge : Allowed 0 (endpoint x p) a k

namespace Middle

variable (M : Middle T y)

def stop := endpoint M.a M.q

def gain := earned (-T.gate) 0 M.p+M.k+earned 0 T.gate M.q

theorem jump : |(endpoint M.x M.p:ℝ)-M.a| ≤ 2 ∧ (M.k:ℝ) ≤ 1 := by
  obtain ⟨b,hb,h⟩ := M.edge
  rw [abs_le]
  norm_cast
  rcases h with h|⟨k,hk,hh⟩
  · omega
  · unfold Marks.Link at hh
    omega

end Middle

namespace Change

variable (E : Change P Q s y z)
include E

theorem option_price (M : Middle T y) (hl : Forward T A y m M.x g u)
    (hr : Backward T A y M.stop l v) :
    g+M.gain+l ≤ (u+v+10*T.L+T.τ)*T.Z := by
  obtain ⟨k,hk,hk'⟩ := hl
  obtain ⟨j,hj,hj'⟩ := hr
  have h₁ := hk.extend (i := endpoint M.x M.p) ⟨_,M.left,rfl,rfl⟩ E.old T.neg_height T.zero
    (by linarith only [P.room.left,T.real_pos,T.gate_le]) (by linarith only [T.gate_pos'])
  have h₂ := hj.extend (x := M.a) ⟨_,M.right,rfl,rfl⟩ E.old T.zero T.height
    T.gate_pos'.le (by linarith only [P.room.right,T.real_pos,T.gate_le])
  have hlo : -2*(T.r:ℝ) ≤ 0 := by linarith only [T.real_pos]
  have hhi : 0 ≤ 2*(T.r:ℝ) := by linarith only [T.real_pos]
  obtain ⟨f,hf,hf'⟩ := E.old_front T.zero hlo hhi h₁
  obtain ⟨q,hq,hq'⟩ := E.old_back T.zero hlo hhi h₂
  unfold Middle.gain
  linarith only [hk',hj',hf',hq',hf.option hq M.edge (P.maximum m)]

theorem all_rows (M : Middle T y) (h : A.Front m z (-T.gate) M.x g)
    (h' : A.Back z T.gate M.stop l)
    (hs : (leftGain s+rightGain s-1)*T.Z ≤ g+M.gain+l) :
    Nonempty (Incoming P Q s y m M.x g) ∧ Nonempty (Outgoing P Q s y M.stop l) := by
  have ht : (1:ℝ) < T.H/2-30*T.L-T.τ := by
    rw [T.large]
    linarith only [T.lower,T.τ_one]
  constructor
  · rcases E.classify_left h with hu|hu
    · have hk := E.option_price M hu (E.price_right h')
      linarith only [hk,hs,mul_lt_mul_of_pos_right ht T.Z_pos]
    · exact ⟨hu.choose⟩
  · rcases E.classify_right h' with hu|hu
    · have hk := E.option_price M (E.price_left h) hu
      linarith only [hk,hs,mul_lt_mul_of_pos_right ht T.Z_pos]
    · exact ⟨hu.choose⟩

theorem left_rows (hx : NearZero T.r T.w₀ x) (h : A.Front m z (-T.gate) x g)
    (hs : (leftGain s-1)*T.Z ≤ g) : ∃ I : Incoming P Q s y m x g, I.link z := by
  rcases E.classify_left h with ⟨_,hk,hk'⟩|hu
  · have ha : Anchor T T.B (-T.gate) x := ⟨le_rfl,T.B_K,T.neg_height,
      by linarith only [T.last],by linarith only [T.gate_pos',T.real_pos],
      hx.mono T.pos (by linarith only [T.B_ge,T.gate_small])⟩
    have ht : (1:ℝ) < T.H/2-7*T.L := by rw [T.large]; linarith only [T.lower]
    linarith only [hk',hs,E.old_left ha hk,mul_lt_mul_of_pos_right ht T.Z_pos]
  · exact hu

theorem right_rows (hx : NearZero T.r T.w₀ x) (h : A.Back z T.gate x g)
    (hs : (rightGain s-1)*T.Z ≤ g) : ∃ I : Outgoing P Q s y x g, I.link z := by
  rcases E.classify_right h with ⟨_,hk,hk'⟩|hu
  · have ha : Anchor T T.B T.gate x := ⟨le_rfl,T.B_K,T.height,
      by linarith only [T.gate_pos',T.real_pos],T.last,
      hx.mono T.pos (by linarith only [T.B_ge,T.gate_small])⟩
    have ht : (1:ℝ) < T.H/2-7*T.L := by rw [T.large]; linarith only [T.lower]
    linarith only [hk',hs,E.old_right ha hk,mul_lt_mul_of_pos_right ht T.Z_pos]
  · exact hu

end Change

end
end KPZ.Matching
