module

public import KPZ.Drift.Options

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
variable {j : ℝ → ℝ} {n m : ℕ}

namespace Parabola

theorem linear_memLp (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) (p : ℝ) : MemLp (gain τ (linearDrift p) 0) 2 (σ.prod ν : Measure Pair) := by
  obtain ⟨_,_,h⟩ := moments hρ hl ‖p‖₊ τ.val.toNNReal
  exact ((h τ (le_coe_toNNReal _) 0).1 _ (linearDrift_lipschitz (by simp))).1

theorem clip_memLp (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) (b p : ℝ) : MemLp (gain τ (clip b p) 0) 2 (σ.prod ν : Measure Pair) := by
  obtain ⟨_,_,h⟩ := moments hρ hl ‖p‖₊ τ.val.toNNReal
  exact ((h τ (le_coe_toNNReal _) 0).1 _ (clip_lipschitz b (by simp))).1

theorem gain_zero_memLp (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) : MemLp (gain τ 0 0) 2 (σ.prod ν : Measure Pair) := by
  simpa using linear_memLp hρ hl τ 0

theorem response_integrable (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) :
    Integrable (response τ) (σ.prod ν : Measure Pair) :=
  (((linear_memLp hρ hl τ 1).integrable (by norm_num)).add
    ((linear_memLp hρ hl τ (-1)).integrable (by norm_num))).sub
    (((gain_zero_memLp hρ hl τ).integrable (by norm_num)).const_mul 2)

theorem measurable_delta (τ : Time) (b p : ℝ) : Measurable (delta τ b p) :=
  ((measurable_gain _ _ _).add (measurable_gain _ _ _)).sub
    (measurable_const.mul (measurable_gain _ _ _))

theorem density_bound (hV : 0 < V) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hK : 1 ≤ K) (hM : 0 < M)
    (hh : c*a^2 ≤ (V:ℝ)*b) (hp : |p| * b ≤ M*a)
    (hg : |gap (-b) b (w.1 + clip b (-p))| ≤ K*a) :
    density V (-b) b p w.1 ≤ exp (M*(K+2*M)/c) := by
  have hv := NNReal.coe_pos.mpr hV
  have hk := zero_lt_one.trans_le hK
  unfold clip at hg
  rw [gap_shift (by linarith),neg_mul,← sub_eq_add_neg] at hg
  have hg' : |gap (-b) b w.1| ≤ (K+2*M)*a := by
    have hv' := abs_add_le (gap (-b) b w.1-p*(b- -b)) (p*(b- -b))
    rw [sub_add_cancel,abs_mul,abs_of_pos (by linarith : 0 < b- -b)] at hv'
    linarith only [hv',hg,hp]
  apply exp_le_exp.mpr
  have hs : 0 ≤ b- -b := by linarith
  apply le_trans (sub_le_self _ (by positivity))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hv hc]
  apply le_of_mul_le_mul_right _ hb
  have h₁ := mul_le_mul hp hg' (abs_nonneg _) (mul_pos hM ha).le
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (p*gap (-b) b w.1)) (mul_pos hc hb).le
  rw [abs_mul] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,h₂,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ M*(K+2*M) by positivity)]

theorem unshift (b p : ℝ) (w : Pair) :
    addDrift (clip b (-p)) (addDrift (clip b p) w) = w := by
  simp only [addDrift,add_assoc,clip,← segment_add,add_neg_cancel]
  exact Prod.ext (by change w.1 + clip b 0 = w.1;rw [clip_zero,add_zero]) rfl

theorem reweight (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hK : 1 ≤ K) (hM : 0 < M)
    (hh : c*a^2 ≤ (V:ℝ)*b) (hp : |p| * b ≤ M*a)
    {G : Set Pair} (hm : MeasurableSet G) (hg : ∀ w ∈ G, |gap (-b) b w.1| ≤ K*a)
    (τ : Time) :
    (∫ w in G, delta τ b p w ∂(σ.prod ν : Measure Pair)) ≤
      exp (M*(K+2*M)/c) * ∫ w, response τ w ∂(σ.prod ν : Measure Pair) := by
  let U := (addDrift (clip b (-p))) ⁻¹' G
  let F := U.indicator (delta τ b 0)
  have hF : Measurable F := (measurable_delta _ _ _).indicator
    (hm.preimage (continuous_addDrift _).measurable)
  have he : G.indicator (delta τ b p) = fun w => F (addDrift (segment (-b) b p) w) := by
    funext w
    have hu : addDrift (clip b p) w ∈ U ↔ w ∈ G := by unfold U;rw [mem_preimage,unshift]
    change _ = U.indicator _ (addDrift (clip b p) w)
    by_cases hw : w ∈ G
    · rw [indicator_of_mem hw,indicator_of_mem (hu.mpr hw),delta_shift]
    rw [indicator_of_notMem hw,indicator_of_notMem (mt hu.mp hw)]
  rw [← integral_indicator hm,he,cameron_integral h hV (by linarith) p ν hF,
    ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((response_integrable hρ hl τ).const_mul _) ?_
  · filter_upwards [stable hρ hl τ] with w hw
    change 0 ≤ _ * U.indicator (delta τ b 0) w
    apply mul_nonneg (density_pos _ _ _ _ _).le
    rw [indicator]
    split_ifs
    · exact hw.delta_nonneg b 0
    exact le_rfl
  filter_upwards [stable hρ hl τ] with w hw
  change density V (-b) b p w.1 * U.indicator (delta τ b 0) w ≤ _
  by_cases hu : w ∈ U
  · rw [indicator_of_mem hu]
    exact mul_le_mul (density_bound (w := w) hV ha hb hc hK hM hh hp (hg _ hu))
      (hw.delta_le b) (hw.delta_nonneg _ _) (exp_pos _).le
  rw [indicator_of_notMem hu,mul_zero]
  exact mul_nonneg (exp_pos _).le hw.response_nonneg

end Parabola

end
end KPZ.Drift
