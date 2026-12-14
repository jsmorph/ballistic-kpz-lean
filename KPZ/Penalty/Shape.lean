module

public import KPZ.Penalty.Uniform

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Set

def shape (Λ : ℕ) (u : ℝ) :=
  (rate Λ (u * (tau Λ:ℝ)) - Λ) / (tau Λ:ℝ)

def v (Λ : ℕ) := shape Λ 0

def deficit (Λ : ℕ) (u : ℝ) := v Λ - shape Λ u

def V (Λ : ℕ) (p : ℝ) :=
  sSup ((fun u => shape Λ u + p*u) '' Icc (-((Λ:ℝ)^10)) ((Λ:ℝ)^10))

variable {Λ n : ℕ} {x : ℤ} {u w p q ε : ℝ}

theorem tau_real (Λ : ℕ) : (tau Λ:ℝ) = ((Λ:ℝ)^10)⁻¹ := by simp [tau]

theorem tau_real_pos (hΛ : 0 < Λ) : 0 < (tau Λ:ℝ) := tau_pos hΛ

theorem tau_mul (hΛ : 0 < Λ) : (tau Λ:ℝ) * Λ^10 = 1 := by
  rw [tau_real,inv_mul_cancel₀ (by positivity)]

theorem velocity_iff (hΛ : 0 < Λ) : |u*(tau Λ:ℝ)| ≤ 1 ↔ |u| ≤ (Λ:ℝ)^10 := by
  rw [abs_mul,abs_of_pos (tau_real_pos hΛ),tau_real,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),one_mul]

theorem velocity_lt_iff (hΛ : 0 < Λ) : |u*(tau Λ:ℝ)| < 1 ↔ |u| < (Λ:ℝ)^10 := by
  rw [abs_mul,abs_of_pos (tau_real_pos hΛ),tau_real,← div_eq_mul_inv,
    div_lt_iff₀ (by positivity),one_mul]

theorem scaled_velocity (hΛ : 0 < Λ) (x : ℤ) (n : ℕ) :
    (x:ℝ)/(n*(tau Λ:ℝ)) * (tau Λ:ℝ) = (x:ℝ)/n := by
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ (tau_real_pos hΛ).ne']

theorem attainable (hΛ : 0 < Λ) (hn : 0 < n) (hx : x.natAbs ≤ n) :
    |(x:ℝ)/(n*(tau Λ:ℝ))| ≤ (Λ:ℝ)^10 := by
  rw [← velocity_iff hΛ,scaled_velocity hΛ]
  exact (Fits.at_endpoint hx hn).in_range

theorem shape_even (Λ : ℕ) (u : ℝ) : shape Λ (-u) = shape Λ u := by
  simp only [shape,neg_mul,rate_even]

theorem shape_bounds (hΛ : 0 < Λ) (hu : |u| ≤ (Λ:ℝ)^10) :
    -(Λ:ℝ)/(tau Λ:ℝ) ≤ shape Λ u ∧ shape Λ u ≤ 1/(tau Λ:ℝ) := by
  have hw := (velocity_iff hΛ).mpr hu
  constructor <;> apply div_le_div_of_nonneg_right _ (tau_real_pos hΛ).le <;>
    linarith [rate_upper Λ hw,rate_nonneg Λ hw]

theorem shape_concave (hΛ : 0 < Λ) :
    ConcaveOn ℝ (Icc (-((Λ:ℝ)^10)) ((Λ:ℝ)^10)) (shape Λ) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu w hw a b ha hb hs
  have hh := (rate_concave Λ).2 (abs_le.mp ((velocity_iff hΛ).mpr (abs_le.mpr hu)))
    (abs_le.mp ((velocity_iff hΛ).mpr (abs_le.mpr hw))) ha hb hs
  simp only [shape,smul_eq_mul,← mul_div_assoc,← add_div] at hh ⊢
  apply div_le_div_of_nonneg_right _ (tau_real_pos hΛ).le
  rw [add_mul,mul_assoc a,mul_assoc b]
  linarith [congrArg (· * (Λ:ℝ)) hs]

theorem shape_continuousAt (hΛ : 0 < Λ) (hu : |u| < (Λ:ℝ)^10) :
    ContinuousAt (shape Λ) u :=
  (shape_concave hΛ).continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds (by rw [interior_Icc]; exact abs_lt.mp hu))

theorem shape_le_v (hΛ : 0 < Λ) (hu : |u| ≤ (Λ:ℝ)^10) : shape Λ u ≤ v Λ := by
  have h := (shape_concave hΛ).2 (abs_le.mp hu) (abs_le.mp (by rwa [abs_neg] : |-u| ≤ (Λ:ℝ)^10))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,shape_even,
    show (1:ℝ)/2*u+1/2*(-u) = 0 by ring] at h
  unfold v
  linarith

theorem deficit_nonneg (hΛ : 0 < Λ) (hu : |u| ≤ (Λ:ℝ)^10) : 0 ≤ deficit Λ u :=
  sub_nonneg.mpr (shape_le_v hΛ hu)

theorem V_le {C : ℝ} (h : ∀ u, |u| ≤ (Λ:ℝ)^10 → shape Λ u + p*u ≤ C) : V Λ p ≤ C := by
  have hm : (0:ℝ) ∈ Icc (-((Λ:ℝ)^10)) ((Λ:ℝ)^10) := abs_le.mp (by rw [abs_zero]; positivity)
  refine csSup_le ((show (Icc (-((Λ:ℝ)^10)) ((Λ:ℝ)^10)).Nonempty from ⟨0,hm⟩).image _) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact h _ (abs_le.mpr hu)

theorem le_V (hΛ : 0 < Λ) (p : ℝ) (hu : |u| ≤ (Λ:ℝ)^10) : shape Λ u + p*u ≤ V Λ p := by
  refine le_csSup ?_ ⟨u,abs_le.mp hu,rfl⟩
  refine ⟨v Λ + |p| * (Λ:ℝ)^10,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  apply add_le_add (shape_le_v hΛ (abs_le.mpr hw))
  calc
    p*w ≤ |p*w| := le_abs_self _
    _ ≤ |p| * (Λ:ℝ)^10 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hw) (abs_nonneg _)

theorem v_le_V (hΛ : 0 < Λ) (p : ℝ) : v Λ ≤ V Λ p := by
  simpa [v] using le_V hΛ p (by rw [abs_zero]; positivity : |(0:ℝ)| ≤ (Λ:ℝ)^10)

theorem V_zero (hΛ : 0 < Λ) : V Λ 0 = v Λ := by
  refine le_antisymm (V_le ?_) (v_le_V hΛ _)
  intro u hu
  simpa using shape_le_v hΛ hu

theorem V_le_of_mean {C : ℝ} (hΛ : 0 < Λ)
    (h : ∀ n : ℕ, 0 < n → ∀ x : ℤ, x.natAbs ≤ n →
      mean Λ n x + p*x ≤ C*(n*(tau Λ:ℝ))) : V Λ p ≤ C := by
  let d := C*(tau Λ:ℝ)+Λ
  have hs (m : ℕ) (y : ℤ) (hy : y.natAbs ≤ m) :
      shiftedMean Λ m y + p*y ≤ d*m := by
    rcases m.eq_zero_or_pos with rfl|hm
    · have : y = 0 := by omega
      simp [shiftedMean,this]
    unfold shiftedMean d
    linarith [h m hm y hy]
  have hp : |p| ≤ d := by
    have h₁ := hs 1 1 (by decide)
    have h₂ := hs 1 (-1) (by decide)
    norm_num at h₁ h₂
    exact abs_le.mpr ⟨by linarith [(shifted_bounds Λ 1 (-1)).1],
      by linarith [(shifted_bounds Λ 1 1).1]⟩
  apply V_le
  intro u hu
  have hw := (velocity_iff hΛ).mpr hu
  rw [shape,← le_sub_iff_add_le,div_le_iff₀ (tau_real_pos hΛ),
    sub_le_iff_le_add,rate]
  refine csSup_le ⟨_,rates_nonempty Λ hw⟩ ?_
  rintro _ ⟨m,y,a,hfit,rfl⟩
  have hres : p*(u*(tau Λ:ℝ)-a*y) ≤ d*(1-a*m) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hp (le_sub_iff_add_le.mpr hfit.room)
      (abs_nonneg _) ((abs_nonneg _).trans hp)
  have hblock := mul_le_mul_of_nonneg_left (hs m y hfit.endpoint) hfit.nonneg
  unfold d at hres hblock
  linarith

theorem mean_le_shape (hΛ : 0 < Λ) (hn : 0 < n) (hx : x.natAbs ≤ n) :
    mean Λ n x ≤ shape Λ ((x:ℝ)/(n*(tau Λ:ℝ))) * (n*(tau Λ:ℝ)) := by
  rw [shape,scaled_velocity hΛ,mul_comm (n:ℝ),← mul_assoc,div_mul_cancel₀ _ (tau_real_pos hΛ).ne']
  have h := shifted_le_rate Λ hn hx
  unfold shiftedMean at h
  linarith

theorem mean_le_V (hΛ : 0 < Λ) (p : ℝ) (hx : x.natAbs ≤ n) :
    mean Λ n x + p*x ≤ V Λ p * (n*(tau Λ:ℝ)) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · have : x = 0 := by omega
    simp [this]
  have ht := mul_pos (Nat.cast_pos.mpr hn) (tau_real_pos hΛ)
  have h := mul_le_mul_of_nonneg_right (le_V hΛ p (attainable hΛ hn hx)) ht.le
  rw [add_mul,mul_assoc p,div_mul_cancel₀ _ ht.ne'] at h
  exact (add_le_add_left (mean_le_shape hΛ hn hx) _).trans h

theorem mean_ratio (Λ : ℕ) (x : ℤ) (hn : 0 < n) :
    mean Λ n x / (n*(tau Λ:ℝ)) = (shiftedMean Λ n x / n - Λ) / (tau Λ:ℝ) := by
  rw [div_mul_eq_div_div,shiftedMean,add_div,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0),
    add_sub_cancel_right]

theorem shape_limit (hΛ : 0 < Λ) (hn : 0 < n) (hx : x.natAbs ≤ n) :
    Tendsto (fun k : ℕ => mean Λ (k*n) (k*x) / ((↑(k*n):ℝ)*(tau Λ:ℝ)))
      atTop (𝓝 (shape Λ ((x:ℝ)/(n*(tau Λ:ℝ))))) := by
  rw [shape,scaled_velocity hΛ]
  apply (((rate_limit Λ hn hx).sub_const (Λ:ℝ)).div_const (tau Λ:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (mean_ratio Λ _ (Nat.mul_pos hk hn)).symm

theorem mean_uniform (hΛ : 0 < Λ) (hq : q < (Λ:ℝ)^10) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ q*(n*(tau Λ:ℝ)) →
      |mean Λ n x / (n*(tau Λ:ℝ)) - shape Λ ((x:ℝ)/(n*(tau Λ:ℝ)))| ≤ ε := by
  have ht := tau_real_pos hΛ
  have hq' : q*(tau Λ:ℝ) < 1 := by
    rw [tau_real,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul]
    exact hq
  filter_upwards [eventually_gt_atTop 0,rate_uniform Λ hq' (mul_pos hε ht)] with n hn hr x hx
  have hn' : 0 < (n:ℝ) := by positivity
  have hx' : |(x:ℝ)/n| ≤ q*(tau Λ:ℝ) := by
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn',mul_assoc,mul_comm _ (n:ℝ)]
    exact hx
  have hreach : x.natAbs ≤ n := by
    have h := hx'.trans hq'.le
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn',one_mul] at h
    exact abs_cast_iff.mp h
  rw [abs_sub_le_iff]
  constructor
  · have h := (div_le_iff₀ (mul_pos hn' ht)).mpr (mean_le_shape hΛ hn hreach)
    linarith
  rw [mean_ratio Λ _ hn,shape,scaled_velocity hΛ,← sub_div,div_le_iff₀ ht]
  linarith [hr x hx']

end
end KPZ.Penalty
