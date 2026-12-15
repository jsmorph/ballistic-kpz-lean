module

public import KPZ.Turns.Strip

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

variable {y θ u K : ℝ}

theorem exp_linear (x : ℝ) : exp x ≤ 1+x*exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  linarith only [h]

theorem square_bound (y : ℝ) : y^2 ≤ exp (2*y) ∨ y ≤ 0 := by
  rcases le_or_gt y 0 with h|h
  · exact Or.inr h
  left
  rw [two_mul,exp_add,← sq]
  exact pow_le_pow_left₀ h.le (by linarith only [add_one_le_exp y]) _

theorem positive_bound (y : ℝ) : (max y 0)^2 ≤ exp (3*y) := by
  rcases le_or_gt y 0 with h|h
  · rw [max_eq_right h,zero_pow (by decide)]
    exact (exp_pos _).le
  rw [max_eq_left h.le]
  exact ((square_bound y).resolve_right h.not_ge).trans (exp_le_exp.mpr (by linarith))

theorem value_bound (hy : -M ≤ y) : |y| ≤ M + exp (3*y) := by
  rcases le_or_gt y 0 with h|h
  · rw [abs_of_nonpos h]
    linarith [exp_pos (3*y)]
  rw [abs_of_pos h]
  linarith only [add_one_le_exp (3*y),hy,h]

theorem linear_bound (hθ : 0 < θ) (hθ' : θ ≤ 1) (hy : -M ≤ y) :
    exp (θ*y) ≤ 1+θ*y+θ^2*(M^2+exp (3*y)) := by
  apply (exp_linear _).trans
  rcases le_or_gt y 0 with h|h
  · have hn := mul_nonpos_of_nonneg_of_nonpos hθ.le h
    have hs : y^2 ≤ M^2 := by nlinarith
    have ht : y^2 ≤ M^2+exp (3*y) := hs.trans (le_add_of_nonneg_right (exp_pos _).le)
    linarith only [mul_le_mul_of_nonpos_left (add_one_le_exp (θ*y)) hn,
      mul_le_mul_of_nonneg_left ht (sq_nonneg θ)]
  have hp := mul_pos hθ h
  have hs := (square_bound y).resolve_right h.not_ge
  have he : y^2*exp (θ*y) ≤ M^2+exp (3*y) := by
    apply le_trans _ (le_add_of_nonneg_left (sq_nonneg _))
    apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr (by nlinarith only [h,hθ'])
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg θ),
    mul_le_mul_of_nonneg_left (exp_linear (θ*y)) hp.le]

structure YieldBound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (ε K : ℝ) : Prop where
  finite : Integrable Y μ
  mean : -ε ≤ ∫ r, Y r ∂μ
  square : Integrable (fun r => (max (Y r) 0)^2) μ
  moment : (∫ r, (max (Y r) 0)^2 ∂μ) ≤ K

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}

theorem of_weights (hY : Measurable Y) (hK : 0 < K) (hf : ∀ x, -M ≤ Y x)
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (h₁ : (∫⁻ x, factor (3*Y x) ∂μ) ≤ ENNReal.ofReal K)
    (h₂ : factor (-u) ≤ (∫⁻ x, factor (θ*Y x) ∂μ))
    (hε : u + θ^2*(M^2+K) ≤ θ*η) :
    YieldBound μ Y η K := by
  let G := fun x => exp (3*Y x)
  have hg : ∀ x, 0 < G x := fun _ => exp_pos _
  have hg' : 0 ≤ᵐ[μ] G := Eventually.of_forall fun x => (hg x).le
  have hm : Measurable G := by unfold G; fun_prop
  have hi : Integrable G μ :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hg').mpr
      (h₁.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb : (∫ x, G x ∂μ) ≤ K := by
    rw [← ENNReal.ofReal_le_ofReal_iff hK.le,ofReal_integral_eq_lintegral_ofReal hi hg']
    exact h₁
  have hy : Integrable Y μ := by
    apply ((integrable_const M).add hi).mono hY.aestronglyMeasurable
    filter_upwards with x
    rw [norm_eq_abs]
    exact (value_bound (hf x)).trans (le_norm_self _)
  have hs : Integrable (fun x => (max (Y x) 0)^2) μ := by
    apply hi.mono (by fun_prop)
    filter_upwards with x
    rw [norm_of_nonneg (sq_nonneg _)]
    exact (positive_bound _).trans (le_norm_self _)
  refine ⟨hy,?_,hs,(integral_mono hs hi (fun x => positive_bound _)).trans hb⟩
  let F := fun x => 1+θ*Y x+θ^2*(M^2+G x)
  have hi₁ : Integrable (fun x => 1+θ*Y x) μ := (integrable_const _).add (hy.const_mul θ)
  have hi₂ : Integrable (fun x => θ^2*(M^2+G x)) μ := ((integrable_const _).add hi).const_mul _
  have hF : Integrable F μ := hi₁.add hi₂
  have hf' : ∀ x, exp (θ*Y x) ≤ F x := fun x => linear_bound hθ hθ' (hf x)
  have hF' : 0 ≤ᵐ[μ] F := Eventually.of_forall fun x => (exp_pos _).le.trans (hf' x)
  have he : exp (-u) ≤ ∫ x, F x ∂μ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hF'),
      ofReal_integral_eq_lintegral_ofReal hF hF']
    exact h₂.trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf' x))
  unfold F at he
  rw [integral_add hi₁ hi₂,integral_add (integrable_const _) (hy.const_mul _),
    integral_const_mul,integral_const_mul, integral_add (integrable_const _) hi,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at he
  apply le_of_mul_le_mul_left _ hθ
  linarith only [he,hε,add_one_le_exp (-u),mul_le_mul_of_nonneg_left hb (sq_nonneg θ)]


theorem Flat.strip (F : Flat α) (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ ζ M ε : ℝ, 0 < δ → 0 < ζ → ζ ≤ 1 → 0 < M → 0 < ε →
    ∀ᶠ i : ℕ in F.l, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
    ∃ R : Strip, (R.w:ℝ) ≤ ζ*Dyad.radius α i ∧
      YieldBound (historyLaw R.box n) (R.yieldAt n (amplitude α i) M) ε K := by
  obtain ⟨C,_,hc⟩ := F.free_bound hT (by norm_num : (0:ℝ)<3)
  let K := 1+exp C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro δ ζ M ε hδ hζ hζ' hM hε
  let θ := min 1 (ε/(2*(M^2+K)))
  have hθ : 0 < θ := by unfold θ; positivity
  let u := θ*ε/2
  have hu : 0 < u := by unfold u; positivity
  have h₀ : u + θ^2*(M^2+K) ≤ θ*ε := by
    have he : θ*(2*(M^2+K)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    unfold u
    linarith only [mul_le_mul_of_nonneg_left he hθ.le]
  filter_upwards [F.eventually hc,F.closed hT hδ hζ hζ' hθ hu] with i hc hs n hn hn'
  obtain ⟨a,b,w,S,U,hw,hw',hS,hU,h⟩ := hs n hn hn'
  let R : Strip := ⟨a,b,w,hw,S,U,hS,hU⟩
  have ha := amplitude_pos α i
  have hW := Dyad.radius_pos α i
  have hs' : Short S (Dyad.radius α i) := by
    refine ⟨a,fun x hx => ⟨by exact_mod_cast (hS hx).1,?_⟩⟩
    have he : (x:ℝ) ≤ a+w := by exact_mod_cast (hS hx).2
    linarith only [he,hw',mul_le_mul_of_nonneg_right hζ' hW.le]
  have hm := (meanFixed_le_free _ _ _ _ _).trans (hc n hn' R.box S U (Or.inl hs'))
  rw [meanFixed_history] at hm h
  refine ⟨R,hw',of_weights Measurable.of_discrete hK (R.floor _ _ _)
    hθ (min_le_left _ _) ?_ ?_ h₀⟩
  · apply le_trans (lintegral_mono (R.entry_lower ha (by norm_num : (0:ℝ)<3) hM n))
    rw [lintegral_add_left Measurable.of_discrete,lintegral_const,measure_univ,mul_one]
    unfold K
    rw [ENNReal.ofReal_add (by norm_num) (exp_pos _).le,ENNReal.ofReal_one]
    exact add_le_add_right hm _
  exact h.le.trans (lintegral_mono (R.entry_upper ha hθ M n))

end
end KPZ.Turns
