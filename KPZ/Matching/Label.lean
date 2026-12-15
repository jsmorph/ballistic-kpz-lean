module

public import KPZ.Matching.Meet

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

variable {N : ℝ≥0} {T : Scale} {A : World N} {m n : Bool} {a b g ε : ℝ}
    {x : ℤ} {P : Seed T A}

namespace Inlet

theorem compare (I : Inlet P n a) (ha : a ≤ -(T.r:ℝ)/2)
    (hε : T.τ ≤ ε) (hε' : ε ≤ T.z) (hb : b ∈ T.S)
    (hl : -3*(T.r:ℝ) ≤ b) (hr : b ≤ -3*(T.r:ℝ)/8) (hx : NearZero T.r T.Q x)
    (ht : |b-a| ≤ T.μ.δ T.Q ε*T.r) (hd : |(x:ℝ)-I.pos| ≤ T.μ.δ T.Q ε*T.W)
    (hg : A.Front m A.y b x g) :
    g+I.gain ≤ 3*ε*T.Z ∧ ((3*ε-T.ξ)*T.Z ≤ g+I.gain → m=n) := by
  let J := P.inlet n T.mFourth (by linarith only [T.real_pos]) le_rfl
  let c := -(T.r:ℝ)/4
  have h₁ : Span T.S T.r a c :=
    ⟨I.left,T.mFourth,by linarith only [I.low,T.real_pos],I.high,by unfold c; linarith only [T.real_pos]⟩
  have h₂ : Span T.S T.r b c :=
    ⟨hb,T.mFourth,by linarith only [hl,T.real_pos],by unfold c; linarith only [hr,T.real_pos],
      by unfold c; linarith only [T.real_pos]⟩
  have h₃ := (I.between J h₁.order)
  obtain ⟨w,hw,he,hs⟩ := h₃
  have hδ := T.μ.positive T.Q_one (T.tiny.trans_le hε) (hε'.trans T.z_one)
  have hsite := J.site_bound.mono T.pos (T.M_B.trans T.B_Q)
  obtain ⟨v,hv,hv',hv'',_⟩ := P.localRows.perturb T.Q_one T.Q_le hε (hε'.trans T.z_one)
    h₁ h₂ (by unfold c; linarith only [T.real_pos,ha]) (by unfold c; linarith only [T.real_pos,hr])
    ht (by rw [sub_self,abs_zero]; exact (mul_pos hδ T.real_pos).le)
    (I.site_bound.mono T.pos (T.M_B.trans T.B_Q)) hsite hx hsite hd
    (by rw [sub_self,abs_zero]; exact (mul_pos hδ T.W_pos).le) hw he
  have hp := hg.extend (i := J.pos) ⟨v,hv,hv',rfl⟩ P.sampled hb T.mFourth
    (by linarith only [P.room.left,hl,T.real_pos]) h₂.order
  have hf := (P.leaves n).extend J.leg P.sampled T.mFourth T.zero
    (by linarith only [T.real_pos]) P.fits.2
  have hl₀ := (abs_le.mp (P.down_bound n)).1
  have hu := mul_le_mul_of_nonneg_right hε T.Z_pos.le
  constructor
  · have hu' := hp.bound hf P.sampled T.mFourth
      (by unfold c; linarith only [P.room.left,T.real_pos])
      (by unfold c; linarith only [P.room.right,T.real_pos])
      (P.maximum m)
    unfold c at hv''
    linarith only [hl₀,hu,hu',hv'',hs]
  · intro h
    apply J.unique (P.inlet m T.mFourth (by linarith only [T.real_pos]) le_rfl)
    have hback : A.Back A.y 0 (endpoint J.pos J.after) (P.down n) := by
      rw [J.finish]
      exact P.leaves n
    apply visit_qualified P hp (show Segment (read A.y c 0) J.pos J.after from J.last)
      hback ⟨T.mFourth,T.zero,by unfold c; linarith only [T.real_pos],
        by unfold c; linarith only [T.real_pos],by linarith only [T.real_pos]⟩
    · change _ ≤ g + earned b c v + J.gain + _
      linarith only [hl₀,hu,h,hv'',hs]
    · right
      rw [J.finish]
      exact ⟨by rw [abs_zero]; positivity,Seed.site_near n⟩

theorem separate (I : Inlet P false a) (J : Inlet P true a) (ha : a ≤ -(T.r:ℝ)/2) :
    (I.pos:ℝ)+T.δ*T.W ≤ J.pos := by
  by_contra! hn
  have ht := T.τ_t.trans T.t_z
  have hu : |(I.pos:ℝ)-J.pos| ≤ T.δ*T.W := by
    have hl : (I.pos:ℝ) < J.pos := by exact_mod_cast I.order J
    rw [abs_of_neg (sub_neg.mpr hl)]
    linarith only [hn]
  have hρ := (abs_le.mp (P.up_bound false)).1
  have hξ : (3*T.z-T.ξ)*T.Z ≤ -3*T.τ*T.Z := by
    apply mul_le_mul_of_nonneg_right _ T.Z_pos.le
    unfold Scale.z at ht ⊢
    linarith only [ht,T.tiny]
  have h := J.compare ha ht le_rfl I.left I.low (by linarith only [ha,T.real_pos])
    (I.site_bound.mono T.pos (T.M_B.trans T.B_Q))
    (by rw [sub_self,abs_zero]; exact (mul_pos T.δ_pos T.real_pos).le) hu I.front
  have h' := I.compare ha ht le_rfl J.left J.low (by linarith only [ha,T.real_pos])
    (J.site_bound.mono T.pos (T.M_B.trans T.B_Q))
    (by rw [sub_self,abs_zero]; exact (mul_pos T.δ_pos T.real_pos).le)
    (by rw [abs_sub_comm]; exact hu) J.front
  have hv : P.up false-I.gain+J.gain < (3*T.z-T.ξ)*T.Z :=
    lt_of_not_ge fun he => Bool.false_ne_true (h.2 he)
  have hw : P.up true-J.gain+I.gain < (3*T.z-T.ξ)*T.Z :=
    lt_of_not_ge fun he => Bool.false_ne_true (h'.2 he).symm
  linarith only [hv,hw,hξ,hρ,(abs_le.mp (P.up_bound true)).1]

end Inlet

theorem Outlet.compare (I : Outlet P a) (hb : b ∈ T.S)
    (hl : 3*(T.r:ℝ)/8 ≤ b) (hr : b ≤ 3*(T.r:ℝ)) (hx : NearZero T.r T.Q x)
    (ht : |b-a| ≤ T.μ.δ T.Q T.t*T.r) (hd : |(x:ℝ)-I.pos| ≤ T.μ.δ T.Q T.t*T.W)
    (hg : A.Back A.y b x g) : I.gain+g ≤ 4*T.t*T.Z := by
  have hδ := T.μ.positive T.Q_one T.t_pos T.t_one
  have hzero : NearZero T.r T.Q 0 := (Seed.site_near false).mono T.pos T.Q_one
  have h₁ : Span T.S T.r 0 a := ⟨T.zero,I.right,by linarith only [T.real_pos],
    by linarith only [T.real_pos,I.low],by linarith only [I.high,T.real_pos]⟩
  have h₂ : Span T.S T.r 0 b := ⟨T.zero,hb,by linarith only [T.real_pos],
    by linarith only [T.real_pos,hl],by linarith only [hr,T.real_pos]⟩
  obtain ⟨v,hv,hv',hv'',_⟩ := P.localRows.perturb T.Q_one T.Q_le T.τ_t T.t_one h₁ h₂
    (by linarith only [T.real_pos,I.low]) (by linarith only [T.real_pos,hl])
    (by rw [sub_self,abs_zero]; exact (mul_pos hδ T.real_pos).le) ht
    hzero (I.site_bound.mono T.pos (T.M_B.trans T.B_Q)) hzero hx
    (by rw [sub_self,abs_zero]; exact (mul_pos hδ T.W_pos).le) hd I.first rfl
  have hf := hg.extend (x := 0) ⟨v,hv,hv',rfl⟩ P.sampled T.zero hb h₂.order
    (by linarith only [P.room.right,hr,T.real_pos])
  have hs := (P.entered false).bound hf P.sampled T.zero P.fits.1 P.fits.2 (P.maximum false)
  unfold Outlet.gain
  linarith only [hs,hv'',(abs_le.mp (P.up_bound false)).1,
    mul_le_mul_of_nonneg_right T.τ_t T.Z_pos.le]

end
end KPZ.Matching
