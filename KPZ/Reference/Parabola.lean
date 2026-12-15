module

public import KPZ.Drift.Normalized

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Set

variable {p t ε M v : ℝ}

theorem square_upper (ht : 0 < t) (hε : 0 < ε) (hε' : ε ≤ 1/2) (p x : ℝ) :
    p*x-(1-ε)*(x^2/t) ≤ t*(p^2/4)+ε*p^2*t := by
  have h₀ : 0 < 1-ε := by linarith
  apply le_trans (b := t*p^2/(4*(1-ε)))
  · rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith only [sq_nonneg (2*(1-ε)*x-p*t)]
  rw [div_le_iff₀ (by positivity)]
  have hh : 1 ≤ (1+4*ε)*(1-ε) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ t*p^2 by positivity)]

theorem maximize_error (ht : 0 < t) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    {f : ℝ → ℝ} (hf : ∀ x, |f x + x^2/t| ≤ ε*(x^2/t) + M)
    (h : IsGreatest (range (fun x => f x+p*x)) v) :
    |v-t*(p^2/4)| ≤ ε*p^2*t + M := by
  apply abs_le.mpr
  constructor
  · have h₁ := h.2 (mem_range_self (t*p/2))
    have h₂ := (abs_le.mp (hf (t*p/2))).1
    rw [show (t*p/2)^2/t = t*p^2/4 by field_simp; ring] at h₂
    linarith only [h₁,h₂,show 0 ≤ ε*p^2*t by positivity]
  obtain ⟨x,rfl⟩ := h.1
  have h₁ := square_upper ht hε hε' p x
  have h₂ := (abs_le.mp (hf x)).2
  linarith only [h₁,h₂]

variable {τ : Time} {C q u : ℝ} {F : Passage}

theorem origin_error (h : ShapeAt canonicalHeight canonicalWidth squareCost ε C q τ 0 u F)
    (hC : 0 < C) (hq : 0 < q) (hu : 1 ≤ u) (x : ℝ) :
    |fieldAt F 0 τ.val τ.property x 0 + x^2/τ.val| ≤
      ε*(x^2/τ.val) + C*2^q*u^q*canonicalHeight τ := by
  have ht : 0 < τ.val := τ.property
  have he := h x 0 0 (Or.inr rfl)
  rw [sub_self,abs_zero,zero_div,add_zero,squareCost_apply,
    show τ.val * ((0-x)/τ.val)^2 = x^2/τ.val by field_simp; ring] at he
  refine he.trans (add_le_add_right ?_ _)
  rw [mul_assoc C (2^q),← Real.mul_rpow (by positivity) (by positivity)]
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hh := canonicalHeight_pos τ
  gcongr
  linarith only [hu,hl]

theorem profile_error (hC : 0 < C) (hp : 0 < p) (hε : 0 < ε) :
    ∃ K q : ℝ, 1 ≤ K ∧ 1 ≤ q ∧ ∀ (τ : Time) (u x : ℝ), 1 ≤ u →
      C*u^p*(Drift.radius (canonicalWidth τ) x 0)^(1+(1/2:ℝ))*canonicalHeight τ ≤
        ε*(x^2/τ.val) + K*u^q*canonicalHeight τ := by
  obtain ⟨K,q,hK,_,hq,_,ha⟩ := Drift.absorb hε hC hp (half_pos zero_lt_one)
  refine ⟨K,q,hK,hq,fun τ u x hu => ?_⟩
  have hh := canonicalHeight_pos τ
  have ht : 0 < τ.val := τ.property
  let r := Drift.radius (canonicalWidth τ) x 0
  rcases le_total (C*u^p*r^(1+(1/2:ℝ))*canonicalHeight τ) (ε*(x^2/τ.val)) with hl|hl
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  have hs : 1 < r → ε*r^(1+2*(1/2:ℝ)) ≤ C*u^p*r^(1+(1/2:ℝ)) := by
    intro hr
    have hx : 1 ≤ |x-0|/canonicalWidth τ := le_of_not_gt fun h =>
      hr.not_ge (max_le le_rfl h.le)
    have he : r^(1+2*(1/2:ℝ))*canonicalHeight τ = x^2/τ.val := by
      unfold r Drift.radius
      rw [max_eq_right hx,show 1+2*(1/2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,
        Real.rpow_natCast,div_pow,sq_abs,sub_zero,canonicalWidth_sq,← canonicalHeight_cube τ]
      field_simp
    apply le_of_mul_le_mul_right _ hh
    rw [mul_assoc,he]
    exact hl
  exact (mul_le_mul_of_nonneg_right (ha u r hu (radius_one _ _ _) hs).2 hh.le).trans
    (le_add_of_nonneg_left (by positivity))

theorem rate_bound {K c : ℝ}
    (h : ∀ τ : Time, |τ.val*v-τ.val*M| ≤ c*τ.val+K*canonicalHeight τ) :
    |v-M| ≤ c := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let a := max 1 (K/δ)
  have ha : 1 ≤ a := le_max_left _ _
  have hp := zero_lt_one.trans_le ha
  let t : Time := ⟨a^3,pow_pos hp _⟩
  have he : canonicalHeight t = a :=
    (pow_left_inj₀ (canonicalHeight_pos t).le hp.le (by decide : 3 ≠ 0)).mp
      (canonicalHeight_cube t)
  have hs := h t
  rw [← mul_sub,abs_mul,abs_of_pos t.property,he] at hs
  apply le_of_mul_le_mul_left _ t.property
  refine hs.trans ?_
  have hu := (div_le_iff₀ hδ).mp (le_max_right 1 (K/δ))
  change c*a^3 + K*a ≤ a^3*(c+δ)
  have hh := mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by decide : 2 ≠ 0)) hδ.le
  linarith only [mul_le_mul_of_nonneg_right (hu.trans hh) hp.le]

theorem rate_eq_of_bounds (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → |v-p^2/4| ≤ ε*p^2) :
    v = p^2/4 := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hp : 0 < p^2+1 := by positivity
  apply le_trans (h (min (δ/(p^2+1)) (1/2)) (by positivity) (min_le_right _ _))
  rw [zero_add]
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith

end
end KPZ.Reference
