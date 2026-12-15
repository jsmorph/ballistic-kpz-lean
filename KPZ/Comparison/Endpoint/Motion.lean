module

public import KPZ.Comparison.Endpoint.Iteration

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

def Motion (b : Bool) (a : ℝ) (T t : ℝ≥0) (x z : ℤ) (R : ℝ) (ρ : Timeline) :=
  ∀ y, Via b a T t x y z (beta t) ρ →
    |(y:ℝ)-x| ≤ R*spatialWidth t ∧ |cost b t (piece b a t ρ) x y| ≤ R*beta t

theorem Motion.mono {ρ : Timeline} (h : Motion b a T t x z E ρ) (ht : 0 < t)
    (he : E ≤ F) : Motion b a T t x z F ρ := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := h y hy
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right he (spatialWidth_pos ht).le),
    h₂.trans (mul_le_mul_of_nonneg_right he (beta_pos _).le)⟩

theorem Motion.shift {ρ : Timeline} (x : ℤ)
    (h : Motion b a T t 0 (z-x) E (spaceMap (Equiv.addRight x) ρ)) :
    Motion b a T t x z E ρ := by
  intro y hy
  have hv : Via b a T t 0 (y-x) (z-x) (beta t) (spaceMap (Equiv.addRight x) ρ) := by
    rw [via_shift,zero_add,sub_add_cancel,sub_add_cancel]
    exact hy
  have hh := h _ hv
  rw [show piece b a t (spaceMap (Equiv.addRight x) ρ) =
      fromSiteAt x (piece b a t ρ) by cases b <;> rfl,cost_shift,zero_add,sub_add_cancel] at hh
  simpa using hh

theorem Hypotheses.motion_eventually (h : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p δ : ℝ, 1 ≤ C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ r : ℝ,
      1 ≤ r → r ≤ (t:ℝ)^δ → ∀ T ≥ t, ∀ z : ℤ, |(z:ℝ)| ≤ D*spatialWidth T →
        ∀ (b : Bool) (a : ℝ), Except process (C*exp (-r)) (Motion b a T t 0 z (C*r^p)) := by
  obtain ⟨C,p,δ,hC,hp,hδ,hc⟩ := h.confined_eventually hD
  let H := 1+maxSpeed*C
  have hH : 1 ≤ H := le_add_of_nonneg_right (mul_pos maxSpeed_pos hC).le
  have hH' : C ≤ H := (le_mul_of_one_le_left hC.le maxSpeed_one).trans
    (le_add_of_nonneg_left zero_le_one)
  obtain ⟨K,P,d,hK,_,hd,hb⟩ := h.compact hH hp.le
  have hK' : K ≤ H+K := le_add_of_nonneg_left (zero_le_one.trans hH)
  have hH'' : H ≤ H+K := le_add_of_nonneg_right hK.le
  refine ⟨H+K,max p P,min δ d,hH.trans hH'',hp.trans_le (le_max_left _ _),by positivity,?_⟩
  filter_upwards [hc,hb,eventually_ge_atTop 1] with t hc hb ht r hr hr' T hT z hz b a
  have ht₀ := zero_lt_one.trans_le ht
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ := hc _ hr (hr'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_left _ _))) _ hT z hz b a
  have h₂ := hb _ hr (hr'.trans (rpow_le_rpow_of_exponent_le ht' (min_le_right _ _))) b
  apply ((h₁.and (h₂.pull (piece_law b a t))).mono
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (add_le_add hH' le_rfl) (exp_pos _).le :
      _ ≤ (H+K)*exp (-r))).imp
  rintro ρ ⟨h₁,h₂⟩ y hy
  have hw := spatialWidth_pos ht₀
  have hh : |(y:ℝ)| ≤ H*r^p*spatialWidth t := by
    have hm := mul_le_mul_of_nonneg_right (h₁ _ hy) (mul_pos maxSpeed_pos hw).le
    rw [radius_mul ht₀] at hm
    have hr₀ := zero_lt_one.trans_le hr
    unfold H
    linarith only [hm,show 0 < r^p*spatialWidth t by positivity]
  rw [Int.cast_zero,sub_zero]
  exact ⟨hh.trans (mul_le_mul_of_nonneg_right (power_mono hr (zero_le_one.trans hH) hH''
    (le_max_left _ _)) hw.le),
    (h₂ 0 y (by simpa using (abs_nonneg _).trans hh) hh).2.trans
      (mul_le_mul_of_nonneg_right (power_mono hr hK.le hK' (le_max_right _ _)) (beta_pos _).le)⟩

theorem motion_raw (T : ℝ≥0) (ht : 1 ≤ t) (b : Bool) (a : ℝ) (x z : ℤ) (hr : 1 ≤ r)
    (hR : 3*exp 1*t+r ≤ H) (hR' : speed*t ≤ H) :
    Except process (3*exp 1*exp (-r)) (Motion b a T t x z ((1+speed)*H)) := by
  have hs := speed_pos
  have h₁ : 0 ≤ H := (mul_nonneg hs.le t.coe_nonneg).trans hR'
  have h₂ : H ≤ (1+speed)*H := le_mul_of_one_le_left h₁ (by linarith)
  have h₃ := h₂.trans (le_mul_of_one_le_right (by positivity) (beta_one_le t))
  have h₄ : H ≤ (1+speed)*H*spatialWidth t := by
    have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
    have hb := (div_le_iff₀ hs).mp (spatialWidth_lower ht)
    linarith only [mul_le_mul_of_nonneg_right ((beta_one_le t).trans hb) h₁,mul_nonneg h₁ hw.le]
  apply ((raw b x r t).pull (piece_law b a t)).imp
  intro ρ hw y hy
  have hr₀ := zero_lt_one.trans_le hr
  refine ⟨(hw.travel hy.first).trans (hR.trans h₄),abs_le.mpr ⟨?_,?_⟩⟩
  · exact (neg_le_neg (hR.trans h₃)).trans (hw.bound (by positivity) t y)
  · exact (cost_upper _ _ _ _ _).trans (hR'.trans h₃)

theorem Hypotheses.motion (h : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p : ℝ, 1 ≤ C ∧ 0 < p ∧ ∀ T t : ℝ≥0, 1 ≤ t → t ≤ T → ∀ r : ℝ,
      1 ≤ r → ∀ x z : ℤ, |(z:ℝ)-x| ≤ D*spatialWidth T →
        ∀ (b : Bool) (a : ℝ), Except process (C*exp (-r)) (Motion b a T t x z (C*r^p)) := by
  obtain ⟨C,p,δ,hC,hp,hδ,hc⟩ := h.motion_eventually hD
  obtain ⟨S,hc⟩ := eventually_atTop.mp hc
  let K := (3*exp 1+speed)*((S:ℝ)+1)+1
  let B := max C (max (3*exp 1) ((1+speed)*K))
  let P := max p (max 1 (1/δ))
  have hB : C ≤ B := le_max_left _ _
  have hP : p ≤ P := le_max_left _ _
  refine ⟨B,P,hC.trans hB,hp.trans_le hP,?_⟩
  intro T t ht hT r hr x z hz b a
  have hr₀ := zero_lt_one.trans_le hr
  by_cases hh : S ≤ t ∧ r ≤ (t:ℝ)^δ
  · have hu := hc t hh.1 r hr hh.2 T hT (z-x) (by simpa) b a
    apply ((hu.pull (spaceMap_law (Equiv.addRight x))).mono
      (mul_le_mul_of_nonneg_right hB (exp_pos _).le)).imp
    intro ρ hw
    exact (Motion.shift x hw).mono (zero_lt_one.trans_le ht) (power_mono hr (zero_le_one.trans hC) hB hP)
  have hs := speed_pos
  have h₀ : 3*exp 1*((S:ℝ)+1)+1 ≤ K := by
    unfold K
    linarith only [mul_pos hs (by positivity : 0 < (S:ℝ)+1)]
  have h₁ : 3*exp 1*t+r ≤ K*r^P := (raw_error hδ hr hh).trans
    (power_mono hr (by positivity) h₀ (le_max_right _ _))
  have h₂ : speed*t ≤ K*r^P := by
    have he := large_parameter hδ (show 1/δ ≤ P from
      (le_max_right _ _).trans (le_max_right _ _)) hr hh
    apply (mul_le_mul_of_nonneg_left he hs.le).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold K
    linarith only [mul_pos (by positivity : 0 < 3*exp 1) (by positivity : 0 < (S:ℝ)+1)]
  have h₃ : 3*exp 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  apply ((motion_raw T ht b a x z hr h₁ h₂).mono
    (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)).imp
  intro ρ hw
  apply hw.mono (zero_lt_one.trans_le ht)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

end
end KPZ.Comparison.Endpoint
