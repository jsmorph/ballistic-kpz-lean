module

public import KPZ.GaussianLimits.Coupling
public import KPZ.Response.GainControl
public import KPZ.Fields.Relative

@[expose] public section

namespace KPZ.GaussianLimits

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Profiles KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Equilibrium.Profile} {κ : ℕ → ℕ} {A W : Curve}
  {σ : LineLaw} {ν : FieldLaw} {D V : ℝ≥0}
open Response Equilibrium Fields Calibration Comparison.Endpoint
variable {m n : ℕ} {x : Heights} {ω : Slice} {c u : ℝ}

def CompactGain (m n : ℕ) (X : Heights × Slice) : Prop :=
  (∀ i : ℤ, |(i:ℝ)| ≤ 1 + spatialWidth n*m →
    reward n X i ≤ (beta n)⁻¹ * gain walk n 0 X) ∧
  ∃ i : ℤ, |(i:ℝ)| ≤ m*spatialWidth n ∧ (beta n)⁻¹ * gain walk n 0 X ≤ reward n X i

private theorem upper (hn : 0 < n) (hw : 1 ≤ spatialWidth n) (hc : 0 < c)
    (hs : (2*u+(c/4)*(1+m))*beta n ≤ speed*n)
    (hω : Regular ω) (hx : WalkCosts n c u x) (hp : PathCosts n c u (reverse ω))
    (i : ℤ) (hi : |(i:ℝ)| ≤ 1 + spatialWidth n*m) :
    reward n (x,ω) i ≤ (beta n)⁻¹ * gain walk n 0 (x,ω) := by
  have hr := width_pos_nat hn
  have hb := beta_pos (n:ℝ≥0)
  rw [reward,← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ hb.le
  by_cases h : passageScore 0 i (reverse ω) = ⊥
  · have he := (le_abs_self _).trans (hx i)
    have hg := hp.lower hω x
    have hd : costSlope n (c/4)*|(i:ℝ)| ≤ c/4*(1+m)*beta n := by
      have hi' : |(i:ℝ)| ≤ (1+m)*spatialWidth n := by linarith
      apply (mul_le_mul_of_nonneg_left hi'
        (costSlope_pos (Nat.cast_pos.mpr hn) (by positivity : 0 < c/4)).le).trans_eq
      unfold costSlope
      field_simp
    simp only [score0,h,WithBot.unbotD_bot,Nat.cast_zero]
    linarith
  · have he := candidate_le walk x hω 0 i
    simp only [candidate,h,↓reduceIte] at he
    simp only [score0,gain,Response.output,walk_zero,sub_zero,NNReal.coe_natCast]
    exact sub_le_sub he le_rfl

private theorem lower (hn : 0 < n) (hc : 0 < c) (hm : 12/c*u ≤ m)
    (hω : Regular ω) (hx : WalkCosts n c u x) (hp : PathCosts n c u (reverse ω)) :
    ∃ i : ℤ, |(i:ℝ)| ≤ m*spatialWidth n ∧
      (beta n)⁻¹ * gain walk n 0 (x,ω) ≤ reward n (x,ω) i := by
  obtain ⟨B,w,hp',he⟩ := evolution_attained (fun i => walk i x) hω 0
  have hw := width_pos_nat hn
  have hb := beta_pos (n:ℝ≥0)
  refine ⟨endpoint 0 w,?_,?_⟩
  · have hh := hp.lower hω x
    have hi := hp.constrained hx hp' he (visits.finish _ _)
    have hd : costSlope n (c/4)*|(endpoint 0 w:ℝ)| ≤ 3*u*beta n := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right hm hw.le)
    apply le_of_mul_le_mul_left _ (costSlope_pos (Nat.cast_pos.mpr hn) (by positivity : 0 < c/4))
    exact hd.trans_eq (by unfold costSlope;field_simp;ring)
  · have hs : (score w : WithBot ℕ) ≤ passageScore 0 (endpoint 0 w) (reverse ω) :=
      (fromSite_score (hω.2 0)).mp ⟨B,w,hp',by rw [endpoint_disp];ring,le_rfl⟩
    have hd : (score w:ℝ) ≤ score0 0 (endpoint 0 w) (reverse ω) := by
      unfold score0
      cases ha : passageScore 0 (endpoint 0 w) (reverse ω) using WithBot.recBotCoe with
      | bot => rw [ha] at hs; exact (WithBot.not_coe_le_bot _ hs).elim
      | coe k => rw [ha] at hs; simpa using WithBot.coe_le_coe.mp hs
    simp only [reward,gain,Response.output,walk_zero,sub_zero,NNReal.coe_natCast,he,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (sub_le_sub (add_le_add le_rfl hd) le_rfl) hb.le

theorem compact_gain (hw : WidthUpper) (V : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw V n) δ (CompactGain m n) := by
  have hk := local_of_growth angular_contraction Centered.tail beta_growth
    (show (0.99:ℝ) < 1 by norm_num)
  obtain ⟨c,hc,hc',h⟩ := path_cost_tails hk.estimates_of_fixed beta_growth
  obtain ⟨A,_,ha⟩ := (diffusive_walk V).walk_cost_tails (translate_law V) hw hc hc' (le_refl 24)
  obtain ⟨B,_,hb⟩ := h 24
  let u := max 1 ((A+B)/δ)
  have hu : 1 ≤ u := le_max_left _ _
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have he : A/u^24 + B/u^24 ≤ δ := by
    rw [← add_div,div_le_iff₀ (by positivity),mul_comm]
    exact ((div_le_iff₀ hδ).mp (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hu (by decide)) hδ.le)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (12/c*u)] with m hm
  have ht := beta_div_tendsto.const_mul (2*u+(c/4)*(1+m))
  rw [mul_zero] at ht
  filter_upwards [ha,tendsto_natCast_atTop_atTop.eventually hb,
    tendsto_natCast_atTop_atTop.eventually (ht.eventually_lt_const speed_pos),
    tendsto_natCast_atTop_atTop.eventually ((spatialWidth_tendsto beta_growth).eventually_ge_atTop 1),
    eventually_gt_atTop 0] with n h₁ h₂ hs h₃ hn
  have hs' : (2*u+c/4*(1+m))*beta n ≤ speed*n := by
    rw [← div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ)),mul_div_assoc,← NNReal.coe_natCast n]
    exact hs.le
  have h₄ : Except (walkLaw V) (A/u^24) (WalkCosts n c u) := h₁ u hu
  have h₅ : Except (clocks n) (B/u^24) (PathCosts n c u) := h₂ u hu
  have hw' : Except (sampleLaw V n) (A/u^24) (fun p => WalkCosts n c u p.1) :=
    h₄.pull measurePreserving_fst
  have hp' : Except (sampleLaw V n) (B/u^24) (fun p => PathCosts n c u (reverse p.2)) :=
    h₅.pull ((reverse_clocks n).comp measurePreserving_snd)
  apply ((hw'.and hp').mono he).eventually
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae n)] with p hp hq
  exact ⟨upper hn h₃ hc hs' hp hq.1 hq.2,lower hn hc hm hp hq.1 hq.2⟩

end
end KPZ.GaussianLimits
