module

public import KPZ.Comparison.Shape.Bill

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {s u : ℝ}

theorem Cone.doubling (hq : Cone q) (hw : WindowTail) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℝ, continued q (2*z) ≤ A*continued q z := by
  obtain ⟨A,hA,h⟩ := hw.doubling
  have hp := hq.pos
  have h₁ : q/2 ≤ q := half_le_self hp.le
  have h₂ := div_pos (hw.loss_pos (half_pos hp) (h₁.trans hq.lt.le)) (half_pos hp)
  let B := 2*incline q/(loss (q/2)/(q/2))
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro z
  rcases lt_or_ge |z| (q/2) with hz|hz
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (hq.nonneg z))
    rw [← continued_abs q (2*z),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← continued_abs q z,
      inside (by rw [abs_of_nonneg (by positivity : 0 ≤ 2*|z|)]; linarith),
      inside (by rw [abs_abs]; linarith)]
    rcases eq_or_ne z 0 with rfl|he
    · simp [loss_zero]
    exact h _ (abs_pos.mpr he) (by linarith [hq.lt])
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hq.nonneg z))
    have hh := hq.linear (half_pos hp) h₁ hz
    have hb : 0 ≤ B := div_nonneg (mul_nonneg zero_le_two hq.incline_nonneg) h₂.le
    have ha := mul_le_mul_of_nonneg_left hh hb
    rw [← mul_assoc,show B*(loss (q/2)/(q/2)) = 2*incline q by
      exact div_mul_cancel₀ _ h₂.ne'] at ha
    have hu := hq.upper (2*z)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
    linarith only [ha,hu]

theorem Cone.scale (hq : Cone q) (hd : ∀ z : ℝ, continued q (2*z) ≤ A*continued q z)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (he : η*A ≤ ε) (z : ℝ) :
    continued q ((1+η)*z) ≤ (1+ε)*continued q z := by
  have h := hq.convex.2 (Set.mem_univ z) (Set.mem_univ (2*z)) (sub_nonneg.mpr hη')
    hη (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  rw [show (1-η)*z+η*(2*z) = (1+η)*z by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_left (hd z) hη,
    mul_le_mul_of_nonneg_right he (hq.nonneg z),mul_nonneg hη (hq.nonneg z)]

theorem Cone.variation (hq : Cone q) (hw : WindowTail) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s u : ℝ, 0 < s → s ≤ u → u ≤ (1+δ)*s →
      ∀ z : ℝ, bill q s z ≤ (1+ε)*bill q u z := by
  obtain ⟨A,hA,h⟩ := hq.doubling hw
  let δ := min (ε/A) 1
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,min_le_right _ _,?_⟩
  intro s u hs hu hd z
  have hp := hs.trans_le hu
  have h₁ := hq.scale h hδ.le (min_le_right _ _) ((le_div_iff₀ hA).mp (min_le_left _ _)) (z/u)
  have h₂ : continued q (z/s) ≤ continued q ((1+δ)*(z/u)) := by
    apply hq.monotone
    rw [abs_mul,abs_div,abs_div,abs_of_pos hs,abs_of_pos hp,abs_of_pos (by positivity : 0 < 1+δ),
      ← mul_div_assoc,div_le_div_iff₀ hs hp]
    linarith only [mul_le_mul_of_nonneg_left hd (abs_nonneg z)]
  rw [bill,bill,mul_left_comm (1+ε)]
  exact mul_le_mul hu (h₂.trans h₁) (hq.nonneg _) hp.le

theorem Cone.distance (hq : Cone q) (hw : WindowTail) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ z,
      |z|/spatialWidth t ≤ L*(1+bill q t z/beta t) := by
  have hp := hq.pos
  have hc := div_pos (hw.loss_pos hp hq.lt.le) hp
  let B := speed/(loss q/q)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro t ht z
  have ht₀ := zero_lt_one.trans_le ht
  have ht' := NNReal.coe_pos.mpr ht₀
  have hb := beta_pos t
  have h₁ := spatialWidth_pos ht₀
  have h₂ := angularWidth_pos ht₀
  have h₃ := hq.bill_nonneg ht'.le z
  have h₄ := div_nonneg h₃ hb.le
  rcases le_or_gt |z| (spatialWidth t) with hz|hz
  · exact ((div_le_one h₁).mpr hz).trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (le_add_of_nonneg_right h₄))
  rcases le_or_gt (angularWidth t) q with hy|hy
  · have hu : beta t / (t:ℝ) ≤ loss 1 :=
      le_of_not_gt fun h => (hy.trans_lt hq.lt).ne (width_one h.le)
    have he := hq.bill_lower ht' h₂ hy (z := z) (by rw [mul_comm]; exact hz.le)
    have hh : loss (angularWidth t) / angularWidth t = beta t/spatialWidth t := by
      rw [← angularWidth_loss ht₀ hu,spatialWidth,mul_div_mul_left _ _ ht'.ne']
    rw [hh,div_mul_eq_mul_div,mul_comm (beta t),← div_mul_eq_mul_div] at he
    exact ((le_div_iff₀ hb).mpr he).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left
        (by positivity) (le_max_left _ _)))
  · have he := hq.bill_lower ht' hp le_rfl (z := z) (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hy.le ht'.le).trans hz.le)
    have h₅ : speed * |z| ≤ B*bill q t z := by
      have h := mul_le_mul_of_nonneg_left he (div_pos speed_pos hc).le
      rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at h
      exact h
    have h₆ := (div_le_iff₀ speed_pos).mp (spatialWidth_lower ht)
    have h₇ : |z| / spatialWidth t ≤ B * (bill q t z/beta t) := by
      rw [← mul_div_assoc,div_le_div_iff₀ h₁ hb]
      linarith only [mul_le_mul_of_nonneg_left h₆ (abs_nonneg z),
        mul_le_mul_of_nonneg_right h₅ h₁.le]
    exact h₇.trans (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left zero_le_one) h₄
      (zero_le_one.trans (le_max_left _ _)))

end
end KPZ.Comparison.Shape
