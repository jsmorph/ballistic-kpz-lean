module

public import KPZ.Superlinear.Crossing

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

open scoped Witness

namespace Linear

variable (F : Linear α) {δ M : ℝ} {d : ℤ}

theorem price_time (hδ : 0 < δ) (hM : 0 < M) :
    ∀ᶠ i in F.l, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → M < n*F.high i / amplitude α i := by
  filter_upwards [F.big ((M+1)/δ) (by positivity)] with i hi n hn
  have ha := amplitude_pos α i
  have ht := price_pos α i
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right
    (mul_le_mul hn hi (by positivity) (by positivity)) ha.le)
  rw [price]
  convert show M < M+1 by linarith using 1
  field_simp

theorem slope_bounds (hz : 0 < M) :
    ∀ᶠ i in F.l, 0 < F.high i ∧ slope (F.high i) * Dyad.radius α i ≤ (1+1/M)*amplitude α i := by
  filter_upwards [F.near (1/M) (by positivity),F.small 1 one_pos,F.big 1 one_pos]
    with i hi hl hh
  rw [one_mul] at hl hh
  have hp := price_pos α i
  refine ⟨hp.trans_le hh,?_⟩
  apply (mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left
    (slope_mono (F.pos i) hl) (by positivity))) (Dyad.radius_pos _ _).le).trans
  rw [mul_assoc,Dyad.radius,angle,slope,mul_comm ((2:ℝ)^i),← mul_assoc (price α i / _),
    div_mul_cancel₀ _ (width_pos hp).ne',price,div_mul_cancel₀ _ (by positivity)]

theorem trial (hd : 0 < d) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ i in F.l,
      ∀ (n : ℕ) (w : ℤ), δ*2^i ≤ (n:ℝ) → n ≤ duration i → 0 < w →
      (w:ℝ) ≤ Dyad.radius α i → ∃ (D : Box) (x y : ℤ), |y-x|=d*w ∧
        p ≤ (law D n).real (crossing {x} {y} ((d+ε)*amplitude α i)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let z := max 1 ((3+4*d)/ε)
  have hz : 1 ≤ z := le_max_left _ _
  have hz' := zero_lt_one.trans_le hz
  obtain ⟨C,hC,h⟩ := F.free_bound (by norm_num : 0 < (1:ℕ)) hz'
  obtain ⟨M,_,h'⟩ := F.free_bound (by norm_num : 0 < (1:ℕ)) (show 0 < 2*z by positivity)
  let b := 1+((z+3)+1)*d
  let R := 1+2*C+((z+3)+1)*(d+1)+(z+3)+mass 1
  have hC' := zero_lt_one.trans_le hC
  have hR : 0 < R := by unfold R; have := mass_nonneg 1; positivity
  refine ⟨testMass (-b) M,testMass_pos _ _,?_⟩
  intro δ hδ
  filter_upwards [F.eventually h,F.eventually h',F.slope_bounds hz',F.price_time hδ hR,
    F.eventually ((amplitude_large F.alpha).eventually_ge_atTop (z*speed))]
    with i h h' hs hr hi n w hn hn' hw hw'
  have ha := amplitude_pos α i
  have hn₁ : n ≤ 1*duration i := by simpa
  have hn₀ : 0 < n := by exact_mod_cast (show (0:ℝ)<δ*2^i by positivity).trans_le hn
  have he := (mul_le_mul_of_nonneg_left hw' (slope_pos hs.1).le).trans hs.2
  have hl : LocalBound n w (z/amplitude α i) C := fun D j k =>
    h n hn₁ D _ _ (Or.inl (short_cell hw' _))
  have hz₁ : z/amplitude α i*speed ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,one_mul]
    exact hi
  obtain ⟨D,x,y,hxy,hb⟩ := crossing_weight ha hz hw hs.1 hd he hC'.le hl hz₁ hn₀ (hr n hn)
  refine ⟨D,x,y,?_,?_⟩
  · have := mul_pos hd hw
    rw [abs_eq_max_neg]
    omega
  have hc : -(z/amplitude α i*((d+ε)*amplitude α i)) ≤ -b-2 := by
    rw [mul_left_comm,div_mul_cancel₀ _ ha.ne']
    have hh := (div_le_iff₀ hε).mp (show (3+4*d)/ε ≤ z from le_max_right _ _)
    unfold b
    linarith only [hh]
  apply large_free (by positivity) hc hb
  rw [← mul_div_assoc]
  exact h' n hn₁ D _ _ (Or.inl (short_singleton (Dyad.radius_pos _ _).le _))

end Linear

end
end KPZ.Superlinear
