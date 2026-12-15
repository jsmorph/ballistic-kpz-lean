module

public import KPZ.Response.LateBoth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

variable {N t T : ℝ≥0} {n : ℕ} {α γ X Y U C d q c A : ℝ}

theorem scale (hN : 1 ≤ N) (hα : 0 < α) (hα' : 2*α ≤ 1)
    (hT : 6*((4*T:ℝ≥0):ℝ) ≤ (N:ℝ)^α) :
    ∃ n : ℕ, (N:ℝ)^α ≤ n ∧ (n:ℝ) ≤ 2*(N:ℝ)^α ∧ ∃ t : ℝ≥0,
      0 < t ∧ T ≤ t ∧ t ≤ N ∧ (n:ℝ≥0)*t = N/12 ∧ (N:ℝ)/t = 3*((4*n:ℕ):ℝ) := by
  obtain ⟨n,hx,hy,s,hs,hl,hu,hb,hr⟩ := meeting_scale hN hα hα' hT
  refine ⟨n,hx,hy,s/4,by positivity,?_,?_,?_,?_⟩
  · rwa [le_div_iff₀' (by norm_num)]
  · exact (div_le_self (by positivity) (by norm_num)).trans hu
  · rw [← mul_div_assoc,hb,div_div]
    norm_num
  · push_cast
    rw [div_div_eq_mul_div,mul_comm _ 4,mul_div_assoc,hr]
    ring

theorem width (ht : 0 < t) (htN : t ≤ N) (hR : (N:ℝ)/t = 3*((4*n:ℕ):ℝ))
    (hC : 0 < C) (hd : 0 < d) (hn : (n:ℝ) ≤ 2*X) (hX : 48*C ≤ d*X)
    (hY : X^2 ≤ Y) (hy : 0 < Y) :
    C/Y * spatialWidth N ≤ d*spatialWidth t/2 ∧ n*(C/Y) ≤ 2*C/X := by
  have hx : 0 < X := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hX) hd.le
  have h := meeting_width (C := 16*C) (X := 4*X) (Y := 16*Y) ht htN hR
    (by positivity) hd (by push_cast; linarith only [hn]) (by linarith only [hX])
    (by linarith only [hY]) (by positivity)
  rw [show 16*C/(16*Y) = C/Y by field_simp,
    show 2*(16*C)/(4*X) = 4*(2*C/X) by field_simp; ring] at h
  push_cast at h
  exact ⟨h.1,by linarith only [h.2]⟩

theorem tilt (hR : (N:ℝ)/t = 3*((4*n:ℕ):ℝ)) (hg : 0 < γ) (hc : 0 < c)
    (hu : 1 ≤ U) (hn : U^2 ≤ (n:ℝ)^γ) (hU : 384*q ≤ c*U) (hq : 0 < q)
    (hA : A ≤ beta N) (hb : ((N:ℝ)/t)^γ * beta N ≤ 4*((N:ℝ)/t)*beta t) :
    q/beta t*(2*(U*beta N)+A) - n*c ≤ -(c/2)*n := by
  have hn' := hn.trans (rpow_le_rpow (by positivity)
    (show (n:ℝ) ≤ (↑(4*n:ℕ):ℝ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) hg.le)
  have h := meeting_tilt (q := 2*q) (c := c/4) hR hg (by positivity)
    (zero_lt_one.trans_le hu) hn' (by linarith only [hU]) hb
  push_cast at h
  rw [mul_div_assoc] at h
  have hh : A ≤ 2*(U*beta N) := hA.trans (by
    linarith only [mul_le_mul_of_nonneg_right hu (beta_pos N).le,beta_pos N])
  linarith only [h,mul_le_mul_of_nonneg_left hh (div_pos hq (beta_pos t)).le]

end Late

end Response

end
end KPZ
