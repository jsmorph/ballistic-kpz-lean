module

public import KPZ.Response.StationaryInput
public import KPZ.Calibration.SpatialWidth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal

def floorSize (n R : ℕ) := beta n * (R / spatialWidth n)

/-- The `p`-moment bounds (sr-loc), at the origin and integer times. -/
def Localized (μ : Measure Heights) : Prop :=
  ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop,
      NormBound (μ.prod (clocks n)) (gain walk n 0) p (C*beta n) ∧
      ∀ R : ℕ, spatialWidth n ≤ R →
        NormBound (μ.prod (clocks n)) (gain walk n 0 - localGain n R (-floorSize n R) 0)
          p (C * beta n * (spatialWidth n / R)^M)

/-- The upper scale comparison in (sq-scale). -/
def WidthUpper : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, spatialWidth n ≤ K * beta n ^ 2

/-- The arbitrary-price estimate (sq-prices). -/
def GaussianPrices (ρ : ProbabilityMeasure Equilibrium.Profile) (V : ℝ≥0) : Prop :=
  ∃ d e C : ℝ, 0 < d ∧ 0 < e ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    PriceComparison (ρ : Measure Equilibrium.Profile) pinned (walkLaw V) walk
      ⌊(n : ℝ)^d * spatialWidth n⌋₊ (C * (n : ℝ)^(-e) * √(spatialWidth n))

theorem width_pos_nat {n : ℕ} (hn : 0 < n) : 0 < spatialWidth n :=
  spatialWidth_pos (by exact_mod_cast hn)

theorem floorSize_pos {n R : ℕ} (hn : 0 < n) (hr : spatialWidth n ≤ R) : 0 < floorSize n R :=
  mul_pos (zero_lt_one.trans_le (beta_one_le _))
    (div_pos ((width_pos_nat hn).trans_le hr) (width_pos_nat hn))

variable {μ : Measure Heights} {z : ℝ}

theorem Localized.gain_bound (h : Localized μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, NormBound (μ.prod (clocks n)) (gain walk n 0) p
      (C*beta n) := by
  obtain ⟨C,hC,hh⟩ := h p hp hp' 1 le_rfl
  exact ⟨C,hC,hh.mono fun _ h' => h'.1⟩

theorem Localized.local_bound (h : Localized μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, spatialWidth n ≤ R →
      NormBound (μ.prod (clocks n)) (localGain n R (-floorSize n R) 0) p (C*beta n) := by
  obtain ⟨C,hC,hh⟩ := h p hp hp' 1 le_rfl
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with n hn hn'
  intro R hr
  apply (hn.1.of_sub (hn.2 R hr) hp).mono
  have hw := width_pos_nat hn'
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  rw [rpow_one]
  have he := (div_le_one (hw.trans_le hr)).mpr hr
  linarith [mul_le_mul_of_nonneg_left he (mul_pos hC ha).le]

theorem large_radius {n : ℕ} (hn : 0 < n) (hz : 0 ≤ z) :
    spatialWidth n ≤ (n : ℝ)^z * spatialWidth n :=
  le_mul_of_one_le_left (width_pos_nat hn).le (one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hz)

theorem radius_ratio {n R : ℕ} (hn : 0 < n) (hz : 0 ≤ z)
    (hR : (n : ℝ)^z * spatialWidth n ≤ R) :
    spatialWidth n / R ≤ (n : ℝ)^(-z) := by
  have hr := (width_pos_nat hn).trans_le ((large_radius hn hz).trans hR)
  rw [rpow_neg (by positivity),← one_div,div_le_div_iff₀ hr (by positivity),one_mul,mul_comm]
  exact hR

private theorem radius_powers {n R : ℕ} {C L : ℝ}
    (hn : 2 ≤ n) (hz : 0 < z) (hL : 0 < L) (hnC : C ≤ n)
    (hnL : speed*L^(7/z) ≤ n) (hR : (n : ℝ)^z * spatialWidth n ≤ R) :
    C * beta n * (spatialWidth n / R)^(7/z) ≤ (n : ℝ)^(-5:ℝ) * beta n ∧
    (n : ℝ)^(-5:ℝ) * beta n + speed*n*(L*beta n/floorSize n R)^(7/z) ≤
      (n : ℝ)^(-4:ℝ) * beta n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hb := beta_one_le (n : ℝ≥0)
  have ha := zero_lt_one.trans_le hb
  have hw := width_pos_nat (n := n) (by omega)
  have hr := hw.trans_le ((large_radius (by omega) hz.le).trans hR)
  have h := Real.rpow_le_rpow (by positivity) (radius_ratio (by omega) hz.le hR)
    (show 0 ≤ 7/z by positivity)
  rw [← rpow_mul hp.le,show -z*(7/z) = -7 by field_simp] at h
  have he : L*beta n/floorSize n R = L*(spatialWidth n/R) := by
    unfold floorSize
    field_simp
  constructor
  · apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hnC ha.le) h
      (by positivity) (by positivity))
    rw [mul_right_comm, show (-5 : ℝ) = 2 + -7 by norm_num,rpow_add hp,rpow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) ha.le
  · rw [he,mul_rpow hL.le (by positivity),show speed*n*(L^(7/z)*(spatialWidth n/R)^(7/z)) =
        (speed*L^(7/z))*n*(spatialWidth n/R)^(7/z) by ring]
    have ht := mul_le_mul (mul_le_mul_of_nonneg_right hnL hp.le) h (by positivity) (by positivity)
    have he' : (n : ℝ)*n*(n : ℝ)^(-7:ℝ) = (n : ℝ)^(-5:ℝ) := by
      rw [← sq,← rpow_two,← rpow_add hp]
      norm_num
    rw [he'] at ht
    have hu := ht.trans (le_mul_of_one_le_right (by positivity) hb)
    apply le_trans (add_le_add le_rfl hu)
    rw [← two_mul,← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (by positivity)) ha.le)
    rw [show (n : ℝ)*(n : ℝ)^(-5:ℝ) = (n : ℝ)^(-4:ℝ) by
      rw [show (-4 : ℝ) = 1 + -5 by norm_num,rpow_add hp,rpow_one]]

theorem Localized.radius_bounds (h : Localized μ) (hz : 0 < z) (hz' : z ≤ 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, (n : ℝ)^z * spatialWidth n ≤ R →
      NormBound (μ.prod (clocks n)) (gain walk n 0 - localGain n R (-floorSize n R) 0)
        6 ((n : ℝ)^(-5:ℝ) * beta n) ∧
      NormBound (μ.prod (clocks n)) (localGain n R (-floorSize n R) 0)
        (6 * ENNReal.ofReal (7/z)) (L*beta n) ∧
      (n : ℝ)^(-5:ℝ) * beta n + speed*n*(L*beta n/floorSize n R)^(7/z) ≤
        (n : ℝ)^(-4:ℝ) * beta n := by
  have hq : 1 ≤ 7/z := (one_le_div hz).mpr (by linarith)
  have hp : 1 ≤ 6 * ENNReal.ofReal (7/z) := by
    apply one_le_mul_of_one_le_of_one_le (by norm_num)
    exact ENNReal.one_le_ofReal.mpr hq
  obtain ⟨C,_,he⟩ := h 6 (by norm_num) (by norm_num) (7/z) hq
  obtain ⟨L,hL,hl⟩ := h.local_bound hp (by finiteness)
  refine ⟨L,hL,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [he,hl,eventually_ge_atTop 2,ht.eventually_ge_atTop C,
    ht.eventually_ge_atTop (speed * L^(7/z))] with n hn hn' hn₂ hnC hnL
  intro R hR
  have hr := (large_radius (by omega : 0 < n) hz.le).trans hR
  have hs := radius_powers hn₂ hz hL hnC hnL hR
  exact ⟨(hn.2 R hr).mono hs.1,hn' R hr,hs.2⟩

theorem Localized.power_error (h : Localized μ) (hz : 0 < z) (hz' : z ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, (n : ℝ)^z * spatialWidth n ≤ R →
      NormBound (μ.prod (clocks n)) (gain walk n 0 - localGain n R (-floorSize n R) 0)
        6 ((n : ℝ)^(-4:ℝ) * beta n) := by
  obtain ⟨_,_,hb⟩ := h.radius_bounds hz hz'
  filter_upwards [hb,eventually_ge_atTop 1] with n hn hn'
  intro R hR
  apply (hn R hR).1.mono
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn' : (1 : ℝ) ≤ n) (by norm_num))
    (zero_le_one.trans (beta_one_le _))

theorem Localized.initial_error [IsProbabilityMeasure μ] (h : Localized μ)
    (hμ : ∀ i, MeasurePreserving (translate i) μ μ) (hi : ∀ i, Integrable (walk i) μ)
    (hz : 0 < z) (hz' : z ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, (n : ℝ)^z * spatialWidth n ≤ R → ∀ i,
      NormBound (μ.prod (clocks n)) (output walk n i - initialOutput walk n R i)
        6 ((n : ℝ)^(-4:ℝ) * beta n) := by
  obtain ⟨L,_,hb⟩ := h.radius_bounds hz hz'
  filter_upwards [hb,eventually_gt_atTop 0] with n hn hn'
  intro R hR i
  have hr := floorSize_pos hn' ((large_radius hn' hz.le).trans hR)
  obtain ⟨he,hl,hu⟩ := hn R hR
  apply (initialOutput_error_at hμ hi (by norm_num) (by positivity : 0 < 7/z) hr he hl i).mono
  simpa only [NNReal.coe_natCast] using hu

variable {V : ℝ≥0}

theorem Localized.gain_integrable (h : Localized (walkLaw V)) :
    ∀ᶠ n : ℕ in atTop, ∀ i, Integrable (gain walk n i) (sampleLaw V n) := by
  obtain ⟨_,_,hg⟩ := h.gain_bound (p := 1) le_rfl (by norm_num)
  exact hg.mono fun _ hn i => (gain_norm_at hn i).finite.integrable le_rfl

theorem tendsto_twice : Tendsto (fun n : ℕ => n+n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id

theorem Localized.second_error (h : Localized (walkLaw V)) (hz : 0 < z) (hz' : z ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, ((n+n : ℕ) : ℝ)^z * spatialWidth (n+n : ℕ) ≤ R →
      NormBound (doubleLaw V n) (secondGain n - restrictedSecond n R)
        6 (((n+n : ℕ) : ℝ)^(-4:ℝ) * beta (n+n : ℕ)) := by
  obtain ⟨L,_,hb⟩ := h.radius_bounds hz hz'
  filter_upwards [tendsto_twice.eventually hb,h.gain_integrable,eventually_gt_atTop 0]
    with n hn hg hn'
  intro R hR
  have hr := floorSize_pos (show 0 < n+n by omega) ((large_radius (by omega) hz.le).trans hR)
  obtain ⟨he,hl,hu⟩ := hn R hR
  rw [Nat.cast_add (R := ℝ≥0)] at he hl
  apply (restrictedSecond_error (by norm_num) (by positivity : 0 < 7/z) hr hg he hl).mono
  simp only [NNReal.coe_natCast,Nat.cast_add] at hu ⊢
  rw [show 2*speed*(n:ℝ) = speed*(n+n : ℝ) by ring]
  exact hu

theorem Localized.cut (h : Localized (walkLaw V)) (hw : WidthUpper) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, spatialWidth n ≤ R →
      |cutCov V n R - limitCov V n| ≤ C * beta n^3 * (spatialWidth n/R) := by
  obtain ⟨K,hK,hk⟩ := hw
  obtain ⟨C,hC,hh⟩ := h 2 (by norm_num) (by norm_num) 2 (by norm_num)
  refine ⟨24*C*K*normalNorm V 4^2 + 1,by positivity,?_⟩
  filter_upwards [hh,hk,eventually_gt_atTop 0] with n hn hn' hp
  intro R hR
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have hw := width_pos_nat hp
  refine (cutCov_error ha hw hC.le hn' hR hn.1.finite ?_).trans ?_
  · intro r hr
    have he := hn.2 r hr
    rw [rpow_two] at he
    exact he
  · gcongr
    linarith

end Response

end
end KPZ
