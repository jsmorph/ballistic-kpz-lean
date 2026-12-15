module

public import KPZ.Mixing.Decay
public import KPZ.Response.SquareBlocks

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles ProbabilityTheory Real

variable {σ : LineLaw} {a b t r C H η : ℝ} {n : ℕ}

def knot (a t : ℝ) (i : ℕ) := a + i*t

@[simp] theorem knot_zero (a t : ℝ) : knot a t 0 = a := by simp [knot]

theorem knot_next (a t : ℝ) (i : ℕ) : knot a t (i+1) = knot a t i + t := by
  simp [knot,add_mul,add_assoc]

theorem knot_end (a b : ℝ) (hn : 0 < n) : knot a ((b-a)/n) n = b := by
  rw [knot,mul_div_cancel₀ _ (by positivity)]
  ring

def variationSum (a t : ℝ) (n : ℕ) (f : Line) :=
  ∑ i ∈ Finset.range n, square t (knot a t i) f

theorem variation_mem (h : RegularLaw σ) (hm : MeanTest σ) (ht : 0 < t) (a : ℝ) (n : ℕ) :
    MemLp (variationSum a t n) 2 (σ : Measure Line) := by
  obtain ⟨_,_,h₁⟩ := square_bounds h hm
  exact memLp_finsetSum _ (fun _ _ => (h₁ t ht _).finite)

theorem variation_integral (h : RegularLaw σ) (hm : MeanTest σ) (ht : 0 < t) (a : ℝ) (n : ℕ) :
    (∫ f, variationSum a t n f ∂(σ : Measure Line)) = n*(second σ 1*t) := by
  have he (x) : (∫ f, square t x f ∂(σ : Measure Line)) = second σ 1*t := by
    simpa only [square,Pi.pow_apply,add_sub_cancel_left,abs_of_pos ht] using hm.square_gap h x (x+t)
  unfold variationSum
  have hi (x) : Integrable (square t x) (σ : Measure Line) := h.gap_sq _ _
  rw [integral_finsetSum _ (fun _ _ => hi _)]
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

private theorem near_count (hr : 1 ≤ r) (n i : ℕ) :
    (((Finset.range n).filter fun j : ℕ => |(i:ℝ)-j| ≤ r).card:ℝ) ≤ 5*r := by
  let d := ⌈r⌉₊
  have hh : (Finset.range n).filter (fun j : ℕ => |(i:ℝ)-j| ≤ r) ⊆ Finset.Icc (i-d) (i+d) := by
    intro j hj
    have hu : |(i:ℝ)-j| ≤ d := (Finset.mem_filter.mp hj).2.trans (Nat.le_ceil _)
    have hi : i ≤ j + d := by exact_mod_cast (by linarith [abs_le.mp hu] : (i:ℝ) ≤ j+d)
    have hj' : j ≤ i + d := by exact_mod_cast (by linarith [abs_le.mp hu] : (j:ℝ) ≤ i+d)
    rw [Finset.mem_Icc]
    omega
  have hc : (Finset.Icc (i-d) (i+d)).card ≤ 2*d+1 := by rw [Nat.card_Icc]; omega
  apply (Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hh).trans hc)).trans
  push_cast
  unfold d
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hr)]

private theorem sum_cov (ht : 0 < t) (hr : 1 ≤ r) (hC : 0 < C)
    (hh : ∀ x, Response.NormBound (σ : Measure Line) (square t x) 2 (H*t))
    (hc : ∀ x y : ℝ, r*t < |x-y| →
      |covariance (square t x) (square t y) (σ : Measure Line)| ≤ C*t^2*r^(-η))
    (a : ℝ) (n i : ℕ) :
    (∑ j ∈ Finset.range n, covariance (square t (knot a t i)) (square t (knot a t j))
      (σ : Measure Line)) ≤ 5*r*(2*(H*t)^2) + n*(C*t^2*r^(-η)) := by
  let X := fun i => square t (knot a t i)
  have hr' := zero_lt_one.trans_le hr
  have hu (j : ℕ) : covariance (X i) (X j) (σ : Measure Line) ≤
      (if |(i:ℝ)-j| ≤ r then 2*(H*t)^2 else 0) + C*t^2*r^(-η) := by
    apply (le_abs_self _).trans
    split
    · apply le_trans _ (le_add_of_nonneg_right (by positivity))
      exact ((hh _).covariance (hh _)).trans_eq (by ring)
    next hj =>
      rw [zero_add]
      apply hc
      rw [knot,knot,add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_pos ht]
      exact mul_lt_mul_of_pos_right (lt_of_not_ge hj) ht
  apply (Finset.sum_le_sum fun j _ => hu j).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Finset.card_range]
  exact add_le_add (mul_le_mul_of_nonneg_right (near_count hr n i) (by positivity)) le_rfl


theorem variance_rate (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ) :
    ∃ C K η : ℝ, 0 < C ∧ 0 < K ∧ 0 < η ∧ ∀ T : ℝ, 0 < T → ∀ a : ℝ, ∀ n : ℕ, 0 < n →
      variance (variationSum a (T/n) n) (σ : Measure Line) ≤
        (K/√(n:ℝ) + C*(√(n:ℝ))^(-η))*T^2 := by
  obtain ⟨H,hH,hh⟩ := square_bounds h hm
  obtain ⟨C,η,hC,hη,hc⟩ := square_decay h hm hl
  refine ⟨C,10*H^2,η,hC,by positivity,hη,?_⟩
  intro T hT a n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ht : 0 < T/n := by positivity
  have hr : 1 ≤ √(n:ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn'.le,one_pow]
    exact_mod_cast hn
  have hX (i : ℕ) := (hh _ ht (knot a (T/n) i)).finite
  have he := variation_mem h hm ht a n
  rw [← covariance_self he.aemeasurable]
  unfold variationSum
  rw [covariance_fun_sum_fun_sum' (fun i _ => hX i) (fun i _ => hX i)]
  apply (Finset.sum_le_sum (fun i _ =>
    sum_cov ht hr hC (hh _ ht) (hc _ ht _ hr) a n i)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hs := sqrt_pos.mpr hn'
  have hr' := sq_sqrt hn'.le
  apply le_of_eq
  field_simp
  nlinarith only [congrArg (fun x => (10:ℝ)*H^2*x) hr']


/-- Quadratic variation along equal subdivisions converges in mean square. -/
theorem quadratic_variation (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (a : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => ∫ f, (variationSum a (T/n) n f-second σ 1*T)^2
      ∂(σ : Measure Line)) atTop (𝓝 0) := by
  obtain ⟨C,K,η,hC,hK,hη,hv⟩ := variance_rate h hm hl
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := ((ht.const_div_atTop K).add
    ((((tendsto_rpow_atTop hη).comp ht).inv_tendsto_atTop).const_mul C)).mul_const (T^2)
  rw [mul_zero,add_zero,zero_mul] at hh
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg (fun _ => sq_nonneg _)) _ hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₀ : 0 < T/n := by positivity
  have he := hv T hT a n hn
  rw [variance_eq_integral (variation_mem h hm h₀ _ _).aemeasurable,
    variation_integral h hm h₀,show (n:ℝ)*(second σ 1*(T/n)) = second σ 1*T by field_simp,
    rpow_neg (sqrt_nonneg _)] at he
  exact he

theorem variation_error (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (a : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => ∫ f, |variationSum a (T/n) n f-second σ 1*T|
      ∂(σ : Measure Line)) atTop (𝓝 0) := by
  have ht := (quadratic_variation h hm hl a hT).sqrt
  rw [sqrt_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg (fun _ => abs_nonneg _)) _ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : MemLp (fun f => variationSum a (T/n) n f-second σ 1*T) 2 (σ : Measure Line) :=
    (variation_mem h hm (by positivity) _ _).sub (memLp_const _)
  have hv := (variance_nonneg _ _).trans_eq (variance_eq_sub he.abs)
  simp only [Pi.pow_apply,Pi.abs_apply,sq_abs] at hv
  exact le_sqrt_of_sq_le (sub_nonneg.mp hv)

end
end KPZ.Mixing
