module

public import KPZ.Response.PriceGrid

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

private theorem sum_bound {f : ℕ → ℝ} {A : ℝ} (n : ℕ) (h : ∀ i, |f i| ≤ A) :
    |∑ i ∈ Finset.range n, f i| ≤ n*A := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun i => |f i|) A (fun i _ => h i)

private theorem sum_sub_bound {f g : ℕ → ℝ} {A : ℝ} (n : ℕ) (h : ∀ i, |f i - g i| ≤ A) :
    |(∑ i ∈ Finset.range n, f i) - ∑ i ∈ Finset.range n, g i| ≤ n*A := by
  rw [← Finset.sum_sub_distrib]
  exact sum_bound n h

private theorem sum_shift_bound {f : ℕ → ℝ} {A : ℝ} (n : ℕ) (h : ∀ i, |f i| ≤ A) :
    |(∑ i ∈ Finset.range n, f (i+1)) - ∑ i ∈ Finset.range n, f i| ≤ 2*A := by
  rw [← Finset.sum_sub_distrib,Finset.sum_range_sub,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

theorem gridSum_shift {f : ℕ → ℕ → ℕ → ℝ} {ε : ℝ} (n : ℕ) (h : ∀ i j k, |f i j k| ≤ ε) :
    |gridSum n (fun i j k => f (i+1) (j+1) (k+1)) - gridSum n f| ≤ 6 * (n : ℝ)^2 * ε := by
  let a := gridSum n (fun i j k => f (i+1) (j+1) k)
  let b := gridSum n (fun i j k => f (i+1) j k)
  have h₁ : |gridSum n (fun i j k => f (i+1) (j+1) (k+1)) - a| ≤ n*(n*(2*ε)) :=
    sum_sub_bound n fun i => sum_sub_bound n fun j => sum_shift_bound n (h _ _)
  have h₂ : |a-b| ≤ n*(2*(n*ε)) :=
    sum_sub_bound n fun i => sum_shift_bound n fun j => sum_bound n (h _ j)
  have h₃ : |b-gridSum n f| ≤ 2*(n*(n*ε)) :=
    sum_shift_bound n fun i => sum_bound n fun j => sum_bound n (h i j)
  apply (abs_sub_le _ a _).trans
  apply le_trans (add_le_add h₁ ((abs_sub_le _ b _).trans (add_le_add h₂ h₃)))
  exact le_of_eq (by ring)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X Y Z : Ω → ℝ} {U V W : Ω' → ℝ} {ε : ℝ}

def priceTest (μ : Measure Ω) (X Y Z : Ω → ℝ) (a b c : ℝ) :=
  ∫ ω, offer (X ω-a) (Y ω-b) (Z ω-c) ∂μ

structure PricesClose (μ : Measure Ω) (X Y Z : Ω → ℝ)
    (ν : Measure Ω') (U V W : Ω' → ℝ) (ε : ℝ) : Prop where
  left : Integrable X μ ∧ Integrable Y μ ∧ Integrable Z μ
  right : Integrable U ν ∧ Integrable V ν ∧ Integrable W ν
  close : ∀ a b c : ℝ, |priceTest μ X Y Z a b c - priceTest ν U V W a b c| ≤ ε

theorem PricesClose.symm (h : PricesClose μ X Y Z ν U V W ε) : PricesClose ν U V W μ X Y Z ε :=
  ⟨h.right,h.left,fun a b c => (abs_sub_comm _ _).le.trans (h.close a b c)⟩

private theorem grid_integral (n : ℕ) (f : ℕ → ℕ → ℕ → Ω → ℝ)
    (hf : ∀ i j k, Integrable (f i j k) μ) :
    Integrable (fun ω => gridSum n (fun i j k => f i j k ω)) μ ∧
      (∫ ω, gridSum n (fun i j k => f i j k ω) ∂μ) =
        gridSum n (fun i j k => ∫ ω, f i j k ω ∂μ) := by
  have h₁ (i j) := integrable_finsetSum (Finset.range n) (fun k _ => hf i j k)
  have h₂ (i) := integrable_finsetSum (Finset.range n) (fun j _ => h₁ i j)
  refine ⟨integrable_finsetSum (Finset.range n) (fun i _ => h₂ i),?_⟩
  unfold gridSum
  rw [integral_finsetSum _ (fun i _ => h₂ i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => h₁ i j)]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun k _ => hf i j k)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem offer_integrable (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (a b c : ℝ) : Integrable (fun ω => offer (X ω-a) (Y ω-b) (Z ω-c)) μ :=
  (integrable_const (0 : ℝ)).sup ((hX.sub (integrable_const a)).sup
    ((hY.sub (integrable_const b)).sup (hZ.sub (integrable_const c))))

private def testGrid (μ : Measure Ω) (X Y Z : Ω → ℝ) (H h : ℝ) (i j k : ℕ) :=
  priceTest μ X Y Z (price H h i) (price H h j) (price H h k)

private theorem approx_integral (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (n : ℕ) (H h : ℝ) :
    Integrable (fun ω => priceApprox n H h (X ω) (Y ω) (Z ω)) μ ∧
      (∫ ω, priceApprox n H h (X ω) (Y ω) (Z ω) ∂μ) =
        h^2 * gridSum n (fun i j k => h + (testGrid μ X Y Z H h (i+1) (j+1) (k+1)
          - testGrid μ X Y Z H h i j k)) := by
  let f (i j k : ℕ) (ω : Ω) := offer (X ω - price H h i) (Y ω - price H h j) (Z ω - price H h k)
  have hf (i j k) : Integrable (f i j k) μ := offer_integrable hX hY hZ _ _ _
  let g (i j k : ℕ) (ω : Ω) := h + (f (i+1) (j+1) (k+1) ω - f i j k ω)
  have hg (i j k) : Integrable (g i j k) μ :=
    (integrable_const _).add ((hf _ _ _).sub (hf _ _ _))
  have he (i j k) : (∫ ω, g i j k ω ∂μ) =
      h + (testGrid μ X Y Z H h (i+1) (j+1) (k+1) - testGrid μ X Y Z H h i j k) := by
    have hi : Integrable (fun ω => f (i+1) (j+1) (k+1) ω - f i j k ω) μ :=
      (hf _ _ _).sub (hf _ _ _)
    unfold g
    rw [integral_add (integrable_const h) hi,integral_const,probReal_univ,one_smul,
      integral_sub (hf _ _ _) (hf _ _ _)]
    rfl
  have eq (ω) : priceApprox n H h (X ω) (Y ω) (Z ω) =
      h^2 * gridSum n (fun i j k => g i j k ω) := by
    simp only [priceApprox,diagonal,g,f,price_succ,sub_add_eq_sub_sub]
  simp only [eq,integral_const_mul]
  obtain ⟨hi,hl⟩ := grid_integral n g hg
  refine ⟨hi.const_mul _,?_⟩
  simp only [hl,he]

private theorem approx_difference (h : PricesClose μ X Y Z ν U V W ε)
    {n : ℕ} {H d : ℝ} (he : (n : ℝ)*d = 2*H) :
    |(∫ ω, priceApprox n H d (X ω) (Y ω) (Z ω) ∂μ) -
      ∫ ω, priceApprox n H d (U ω) (V ω) (W ω) ∂ν| ≤ 24*H^2*ε := by
  let f := testGrid μ X Y Z H d
  let g := testGrid ν U V W H d
  let D (i j k) := f i j k - g i j k
  have h₁ := gridSum_shift (f := D) (ε := ε) n (fun i j k => h.close _ _ _)
  have h₂ : gridSum n (fun i j k => d + (f (i+1) (j+1) (k+1) - f i j k)) -
      gridSum n (fun i j k => d + (g (i+1) (j+1) (k+1) - g i j k)) =
      gridSum n (fun i j k => D (i+1) (j+1) (k+1)) - gridSum n D := by
    simp only [gridSum,D,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  rw [(approx_integral h.left.1 h.left.2.1 h.left.2.2 _ _ _).2,
    (approx_integral h.right.1 h.right.2.1 h.right.2.2 _ _ _).2,← mul_sub,h₂,
    abs_mul,abs_of_nonneg (sq_nonneg d)]
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg d))
  exact le_of_eq (by rw [show d^2 * (6*(n : ℝ)^2*ε) = 6*((n : ℝ)*d)^2*ε by ring,he]; ring)

omit [IsProbabilityMeasure μ] in
theorem residual_aemeasurable (hX : Integrable X μ) (H : ℝ) :
    AEMeasurable (fun ω => residual H (X ω)) μ :=
  aemeasurable_const.sub (aemeasurable_const.max (aemeasurable_const.min hX.aemeasurable))

theorem residual_triple_integrable {H : ℝ} (hH : 0 ≤ H)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ) :
    Integrable (fun ω => residual H (X ω) * residual H (Y ω) * residual H (Z ω)) μ := by
  apply Integrable.of_bound
    (((residual_aemeasurable hX H).mul (residual_aemeasurable hY H)).mul
      (residual_aemeasurable hZ H)).aestronglyMeasurable ((2*H)^2 * (2*H))
  refine Eventually.of_forall fun ω => ?_
  obtain ⟨hx,hx'⟩ := residual_bounds hH (X ω)
  obtain ⟨hy,hy'⟩ := residual_bounds hH (Y ω)
  obtain ⟨hz,hz'⟩ := residual_bounds hH (Z ω)
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hx hy) hz),sq]
  exact mul_le_mul (mul_le_mul hx' hy' hy (by positivity)) hz' hz (by positivity)

private theorem residual_price_upper (h : PricesClose μ X Y Z ν U V W ε)
    {H : ℝ} (hH : 0 ≤ H) :
    (∫ ω, residual H (X ω) * residual H (Y ω) * residual H (Z ω) ∂μ) -
      (∫ ω, residual H (U ω) * residual H (V ω) * residual H (W ω) ∂ν) ≤ 24*H^2*ε := by
  have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*H)
  have ht := ((hl.const_mul 3).mul_const ((2*H)^2)).const_add (24*H^2*ε)
  simp only [mul_zero,zero_mul,add_zero] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  let d := 2*H*(1 / ((n : ℝ)+1))
  have hd : 0 ≤ d := by unfold d; positivity
  have he : ((n+1 : ℕ) : ℝ)*d = 2*H := by
    unfold d
    rw [Nat.cast_add_one]
    field_simp
  have h₁ := (approx_integral h.left.1 h.left.2.1 h.left.2.2 (n+1) H d).1
  have h₂ := (approx_integral h.right.1 h.right.2.1 h.right.2.2 (n+1) H d).1
  have h₃ := residual_triple_integrable hH h.left.1 h.left.2.1 h.left.2.2
  have h₄ := residual_triple_integrable hH h.right.1 h.right.2.1 h.right.2.2
  have hu := integral_mono h₃ h₁ (fun ω => priceApprox_lower hH hd he _ _ _)
  have he' := integral_mono h₂ (h₄.add (integrable_const (3*d*(2*H)^2)))
    (fun ω => priceApprox_upper hH hd he _ _ _)
  rw [integral_add' h₄ (integrable_const _),integral_const,probReal_univ,one_smul] at he'
  have hd' := (abs_le.mp (approx_difference h he)).2
  change _ ≤ 24*H^2*ε + 3*d*(2*H)^2
  linarith

/-- A bound for every expected maximum controls the mixed third moment after clipping. -/
theorem PricesClose.residual_triple (h : PricesClose μ X Y Z ν U V W ε)
    {H : ℝ} (hH : 0 ≤ H) :
    |(∫ ω, residual H (X ω) * residual H (Y ω) * residual H (Z ω) ∂μ) -
      ∫ ω, residual H (U ω) * residual H (V ω) * residual H (W ω) ∂ν| ≤ 24*H^2*ε :=
  abs_sub_le_iff.mpr ⟨residual_price_upper h hH,residual_price_upper h.symm hH⟩

end Response

end
end KPZ
