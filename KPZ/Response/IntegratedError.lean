module

public import KPZ.Response.ClippedWeights

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Fields Calibration

namespace Truncation

open scoped ENNReal

theorem decay (K : ℝ) (m : ℕ) :
    ∀ᶠ n : ℝ≥0 in atTop, K*(n:ℝ)^15*exp (-scale n/2) ≤ ((n:ℝ)^m)⁻¹ := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ht.eventually_ge_atTop K,ht.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop (2*((m:ℝ)+16))] with n hK hn hl
  change 1 ≤ (n:ℝ) at hn
  change 2*((m:ℝ)+16) ≤ log n at hl
  have hn₀ := zero_lt_one.trans_le hn
  have he : exp (-scale n/2) ≤ ((n:ℝ)^(m+16))⁻¹ := by
    rw [show -scale n/2 = -((log (n:ℝ))^2/2) by unfold scale; ring,exp_neg]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    rw [← exp_log (by positivity : 0 < (n:ℝ)^(m+16)),log_pow,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hl (log_nonneg hn)]
  refine le_trans (b := (n:ℝ)^16 * ((n:ℝ)^(m+16))⁻¹) ?_ ?_
  · exact mul_le_mul ((mul_le_mul_of_nonneg_right (show K ≤ (n:ℝ) from hK)
      (by positivity : 0 ≤ (n:ℝ)^15)).trans_eq (by ring)) he (exp_pos _).le (by positivity)
  · rw [pow_add]
    apply le_of_eq
    field_simp

variable {κ : RightList} {e : Experiment κ} {n N : ℝ≥0} {B C D L : ℝ}

theorem marked_cuts (N : ℝ≥0) :
    ∀ᵐ s ∂volume.restrict (Set.Ioc (0:ℝ) N), ∀ᵐ p ∂cutsLaw N s, Marked p := by
  have h := marked N
  rw [time_law] at h
  exact Measure.ae_ae_of_ae_bind (measurable_cutsLaw N).aemeasurable h

theorem discarded_integral (hn : 8 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (he : e.Supported ⌊(n:ℝ)^2⌋₊) (hD : 0 ≤ D) (hL : 4+3*D ≤ L)
    (hC : 1 ≤ C) (h : ∀ t : ℝ≥0, (t:ℝ) ≤ (n:ℝ)^2 →
      (clocks t).real (badSlope n D) ≤ C*(n:ℝ)^10*exp (-scale n))
    (hW : ∀ s t : ℝ≥0, (t:ℝ) ≤ (n:ℝ)^2 →
      ∀ z, NormBound ((clocks s).prod (clocks t)) (weightBound z) 2 B) :
    Experiment.weightMass N (e.discarded n L) ≤
      ENNReal.ofReal (B * errorScale n C * (∑' z, envelope n z) * N) := by
  have hB := (hW 0 N hN 0).nonneg
  have hs : 0 ≤ ∑' z, envelope n z := tsum_nonneg (fun z => (envelope_pos n z).le)
  have hh := errorScale_nonneg n C
  rw [Experiment.weightMass,ENNReal.ofReal_mul (by positivity : 0 ≤ B * errorScale n C *
    (∑' z, envelope n z)),show ENNReal.ofReal (N:ℝ) = volume (Set.Ioc (0:ℝ) N) by simp,
    ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [marked_cuts N, ae_restrict_mem measurableSet_Ioc] with s hp hs
  have h₁ : (s.toNNReal:ℝ) ≤ (n:ℝ)^2 := by
    rw [Real.coe_toNNReal s hs.1.le]
    exact hs.2.trans hN
  have h₂ : (((N:ℝ)-s).toNNReal:ℝ) ≤ (n:ℝ)^2 := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]
    exact (sub_le_self _ hs.1.le).trans hN
  exact Experiment.discarded_at_cut hn he hD hL h₁ hC (h _ h₂) hp (hW _ _ h₂)

/-- The integrated loss from clipping §26's weights is smaller than each inverse
power of n, uniformly over durations through n² and starts within distance n² of zero. -/
theorem integrated_supported (ha : AngularContraction) (hc : Fields.CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ m : ℕ, ∀ᶠ n : ℝ≥0 in atTop,
      ∀ L : ℝ, (log (n:ℝ))^b₀ ≤ L → ∀ N : ℝ≥0, (N:ℝ) ≤ (n:ℝ)^2 →
      ∀ {κ : RightList} (e : Experiment κ), e.Supported ⌊(n:ℝ)^2⌋₊ →
        Experiment.weightMass N (e.discarded n L) ≤ ENNReal.ofReal (((n:ℝ)^m)⁻¹) := by
  obtain ⟨b₀,C,hb,hC,h⟩ := slope_control ha hc hg hs
  obtain ⟨B,hB,hW⟩ := weight_norm
  obtain ⟨A,hA,hE⟩ := envelope_sum
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ⟨b₀,hb,fun m => ?_⟩
  filter_upwards [ht.eventually_ge_atTop 8,h,decay (B*√(3+C)*A) m] with n hn h hd
  change 8 ≤ (n:ℝ) at hn
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  obtain ⟨D,hD,hL,h⟩ := h
  intro L hl N hN κ e he
  refine (discarded_integral hn hN he hD ((hL b₀ le_rfl).trans hl) hC h (hW n hn₁)).trans
    (ENNReal.ofReal_le_ofReal (le_trans ?_ hd))
  have hh := errorScale_nonneg n C
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hE n hn₁)
    (by positivity : 0 ≤ B*(n:ℝ)^4*errorScale n C)) hN (by positivity) (by positivity)).trans_eq ?_
  unfold errorScale
  ring

theorem integrated (ha : AngularContraction) (hc : Fields.CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ m : ℕ, ∀ᶠ n : ℝ≥0 in atTop,
      ∀ L : ℝ, (log (n:ℝ))^b₀ ≤ L → ∀ N : ℝ≥0, (N:ℝ) ≤ (n:ℝ)^2 →
      ∀ (e : Experiment) (g : ℝ), e.Admissible ⌊(n:ℝ)^2⌋₊ g →
        Experiment.weightMass N (e.discarded n L) ≤ ENNReal.ofReal (((n:ℝ)^m)⁻¹) := by
  obtain ⟨b,hb,h⟩ := integrated_supported ha hc hg hs
  refine ⟨b,hb,fun m => ?_⟩
  filter_upwards [h m] with n hn L hl N hN e g he
  exact hn L hl N hN e he.supported

end Truncation

end Response

end
end KPZ
