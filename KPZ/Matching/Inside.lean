module

public import KPZ.Matching.Rejoin

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {a b g l u v : ℝ} {x i j : ℤ} {m n : Bool}

theorem Scale.gate_bound (T : Scale) (m : Bool)
    (hx : |(x:ℝ)-site m| ≤ T.w₀/10*T.W) (hi : |(x:ℝ)-i| ≤ 4*T.s*T.W) :
    NearZero T.r T.w₀ x ∧ NearZero T.r T.w₀ i := by
  have hu : |(site m:ℝ)| ≤ 1 := by cases m <;> norm_num [site]
  have hw : 1 ≤ T.τ*T.W := T.width
  have h₁ := mul_le_mul_of_nonneg_right T.close T.W_pos.le
  have h₂ := mul_le_mul_of_nonneg_right T.short T.W_pos.le
  have h₃ := mul_le_mul_of_nonneg_right T.τ_s T.W_pos.le
  unfold NearZero
  rw [abs_le] at hx hi hu ⊢
  rw [abs_le]
  constructor <;> constructor <;> linarith only [hu,hx,hi,hw,h₁,h₂,h₃]

theorem Middle.distance (M : Middle T y) (h : |(endpoint M.x M.p:ℝ)-M.x| ≤ T.s*T.W)
    (h' : |(M.stop:ℝ)-M.a| ≤ T.s*T.W) :
    |(M.x:ℝ)-M.stop| ≤ 4*T.s*T.W := by
  have hu := M.jump.1
  rw [abs_le] at h h' hu ⊢
  constructor <;> linarith only [h,h',hu,T.width,mul_le_mul_of_nonneg_right T.τ_s T.W_pos.le]

theorem Change.inside (E : Change P Q s y z) (M : Middle T y)
    (h : A.Front m z (-T.gate) M.x g) (h' : A.Back z T.gate M.stop l)
    (hs : (leftGain s+rightGain s-11*T.t)*T.Z ≤ g+M.gain+l) :
    NearZero T.r T.w₀ M.x ∧ NearZero T.r T.w₀ M.stop ∧
      Boxed T.r T.D M.x M.p ∧ Boxed T.r T.D M.a M.q := by
  have hl : (leftGain s+rightGain s-1)*T.Z ≤ g+M.gain+l :=
    le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [T.t_z,T.z_le]) T.Z_pos.le) hs
  obtain ⟨⟨I⟩,⟨O⟩⟩ := E.all_rows M h h' hl
  obtain ⟨ha,hb,hc,hd⟩ := M.charges I O E hl
  obtain ⟨hi,hp,hi',hi''⟩ := M.inside_left I E hc
  obtain ⟨ho,hq,ho',ho''⟩ := M.inside_right O E hd
  have hv := M.distance hi'' ho''
  obtain ⟨n,u,hu,h₁⟩ := I.rejoin E ha T.neg_height (by linarith only [T.gate_le,T.real_pos])
    le_rfl T.zero (by linarith only [T.real_pos]) le_rfl
    (by rw [zero_sub,neg_neg,abs_of_pos T.gate_pos']) hp.start
    (by rw [sub_self,abs_zero]; have := T.s_pos; have := T.W_pos; positivity) hi
  obtain ⟨v,hv',h₂⟩ := O.rejoin E hb T.height le_rfl (by linarith only [T.gate_le,T.real_pos])
    T.zero le_rfl (by linarith only [T.real_pos])
    (by rw [zero_sub,abs_neg,abs_of_pos T.gate_pos']) hp.start hv ho
  have hk : (M.k:ℝ) ≤ T.τ*T.Z := M.jump.2.trans T.score
  change _ ≤ g+(M.beginCost+M.k+M.endCost)+l at hs
  have h₃ : -T.ξ'*T.Z ≤ u+v := by
    linarith only [hs,h₁,h₂,hi',ho',hk,mul_le_mul_of_nonneg_right T.τ_s T.Z_pos.le,
      mul_le_mul_of_nonneg_right T.short T.Z_pos.le,mul_le_mul_of_nonneg_right T.near T.Z_pos.le,
      mul_nonneg (penalty_nonneg T m n) T.Z_pos.le,mul_pos T.t_pos T.Z_pos]
  obtain ⟨hx,hx'⟩ := T.gate_bound n (Q.center n hu hv' h₃) hv
  exact ⟨hx,hx',hp.mono T.pos T.GD,hq.mono T.pos T.GD⟩

end
end KPZ.Matching
