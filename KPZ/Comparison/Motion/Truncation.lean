module

public import KPZ.Comparison.Motion.Scales

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}

theorem estimate_floor (hq : Cone q) (he : ε ≤ 1) (hE : 0 ≤ E)
    (h : Estimate q ε t L E i o ω) : -E ≤ Q0 t i o ω := by
  by_cases hi : passageScore i o ω = ⊥
  · simp only [Q0,score0,hi,WithBot.unbotD_bot,Nat.cast_zero,sub_zero]
    exact (neg_nonpos.mpr hE).trans (mul_nonneg speed_pos.le t.coe_nonneg)
  have hz := hq.bill_nonneg t.coe_nonneg ((o:ℝ)-i)
  linarith only [mul_nonneg (sub_nonneg.mpr he) hz,h.lower hi]

theorem estimate_upper (hw : WindowTail) (ha : AngularContraction) (hq : 1/2 ≤ q)
    (he : ε ≤ 1) (hD : 1 ≤ D) (hP : 0 ≤ P) :
    ∃ B G : ℝ, 0 < B ∧ 0 ≤ G ∧ ∀ t : ℝ≥0, 0 < t → ∀ u : ℝ, 1 ≤ u →
      ∀ (i o : ℤ) (ω : Slice) (L E : ℝ), 0 ≤ E → |(o:ℝ)-i| ≤ D*u^P*spatialWidth t →
      Estimate q ε t L E i o ω → Q0 t i o ω ≤ B*u^G*beta t + E := by
  obtain ⟨A,F,δ,hA,hF,hδ,h⟩ := poly_shape hw ha hD hP
  obtain ⟨T,ht⟩ := eventually_atTop.mp h
  have hs := speed_pos
  let B := 2*A+speed*((T:ℝ)+1)
  let G := max F (1/δ)
  have hB : 2*A ≤ B := le_add_of_nonneg_right (by positivity)
  have hB' : speed*((T:ℝ)+1) ≤ B := le_add_of_nonneg_left (by positivity)
  have hG : F ≤ G := le_max_left _ _
  refine ⟨B,G,by unfold B; positivity,hF.trans hG,?_⟩
  intro t ht' u hu i o ω L E hE hz hh
  have hu' := zero_lt_one.trans_le hu
  have h₀ := NNReal.coe_pos.mpr ht'
  have hb := beta_pos t
  by_cases hm : T ≤ t ∧ u ≤ (t:ℝ)^δ
  · obtain ⟨hv,hl⟩ := ht t hm.1 u hu hm.2
    have h₁ : |(o:ℝ)-i| ≤ q*t := by
      linarith only [hz,hv,h₀,mul_le_mul_of_nonneg_right hq h₀.le]
    have h₂ : |((o:ℝ)-i)/t| ≤ q := by rwa [abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
    have h₃ : |((o:ℝ)-i)/t| ≤ 1 := by
      rw [abs_div,abs_of_pos h₀,div_le_one h₀]
      linarith only [hz,hv,h₀]
    have h₄ := hl 0 (o-i) (by simpa using (abs_nonneg _).trans hz) (by simpa using hz)
    simp only [shapeCost,Int.cast_sub,Int.cast_zero,sub_zero] at h₄
    have h₅ := hh.upper h₁
    rw [bill_inside h₂] at h₅
    have h₆ := power_mono hu (by positivity : 0 ≤ 2*A) hB hG
    linarith only [h₅,h₄,mul_le_mul_of_nonneg_right h₆ hb.le,
      mul_le_mul_of_nonneg_right he (mul_nonneg h₀.le (loss_nonneg h₃))]
  have h₁ := large_parameter hδ (show 1/δ ≤ G from le_max_right _ _) hu hm
  have h₂ := mul_le_mul_of_nonneg_left h₁ hs.le
  rw [← mul_assoc] at h₂
  refine (show Q0 t i o ω ≤ speed*t from cost_upper false t ω i o).trans ?_
  exact (h₂.trans ((mul_le_mul_of_nonneg_right hB' (by positivity)).trans
    (le_mul_of_one_le_right (by unfold B; positivity) (beta_one_le _)))).trans
      (le_add_of_nonneg_right hE)

end
end KPZ.Comparison.Motion
