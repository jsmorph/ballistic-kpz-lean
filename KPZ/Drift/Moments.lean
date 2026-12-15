module

public import KPZ.Drift.Current
public import KPZ.MarkedRows.First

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

open Response (NormBound)

theorem mark {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℝ → Ω → Prop} (hC : 0 ≤ C)
    (h : ∀ u : ℝ, 1 ≤ u → Except μ (C*exp (-u)) (P u)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧
      (∀ u : ℝ, 1 ≤ u → μ.real {ω | u < Y ω} ≤ C*exp 1*exp (-u)) ∧
      ∀ᵐ ω ∂μ, 1 ≤ Y ω ∧ P (Y ω) ω := by
  let Q (u : ℝ) (ω : Ω) := ω ∉ toMeasurable μ {x | ¬P u x}
  have hm : ∀ u, MeasurableSet {ω | Q u ω} :=
    fun _ => (measurableSet_toMeasurable _ _).compl
  have he (u : ℝ) (hu : 1 ≤ u) : μ.real {ω | ¬Q u ω} ≤ C*exp (-u) := by
    simp only [Q,not_not,ofPred_mem_eq,measureReal_def,measure_toMeasurable]
    exact h _ hu
  obtain ⟨Y,hY,hY',ht,hq⟩ := MarkedRows.mark hC Q hm he
  refine ⟨Y,hY,hY',ht,?_⟩
  filter_upwards [hq] with ω hω
  exact ⟨hω.1,by_contra fun hn => hω.2 (subset_toMeasurable _ _ hn)⟩

theorem norms (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (A T : ℝ≥0)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ∞) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : Time, τ.val ≤ T → ∀ y : ℝ,
      ∃ R : Pair → ℝ, Measurable R ∧ (∀ w, 0 ≤ R w) ∧
        NormBound (σ.prod ν : Measure Pair) R q (C*W₀ τ) ∧
        (∀ᵐ w ∂(σ.prod ν : Measure Pair), ∀ g : Line, LipschitzWith A g →
          ∀ x : ℝ, offer τ (addDrift g w) y y ≤ offer τ (addDrift g w) y x → |x-y| ≤ R w) ∧
        ∀ g : Line, LipschitzWith A g →
          NormBound (σ.prod ν : Measure Pair) (gain τ g y) q (C*A₀ τ) := by
  obtain ⟨C,p,hC,hp,h⟩ := current hρ hl A T
  have hc := zero_lt_one.trans_le hC
  have hp' := zero_le_one.trans hp
  let K := C*exp 1
  have hCK : C ≤ K := le_mul_of_one_le_right hc.le (one_le_exp_iff.mpr zero_le_one)
  obtain ⟨D,hD,hb⟩ := Fields.norms_of_exponential (μ := (σ.prod ν : Measure Pair))
    hq hq' (hc.trans_le hCK) p
  refine ⟨max 1 D,le_max_left _ _,fun τ ht y => ?_⟩
  have ha := hl.height_pos τ
  have hw := hl.width_pos τ
  obtain ⟨Y,hY,hY',hYt,he⟩ := mark hc.le (h τ ht y)
  let R (w : Pair) := C*Y w^p*W₀ τ
  have hm : Measurable R := (measurable_const.mul (hY.pow_const p)).mul measurable_const
  have hr (w : Pair) : 0 ≤ R w := by have := hY' w;unfold R;positivity
  have hy : |y-y| ≤ W₀ τ := by simpa using hw.le
  refine ⟨R,hm,hr,?_,?_,fun g hg => ?_⟩
  · apply NormBound.mono _ (mul_le_mul_of_nonneg_right (le_max_right 1 D) hw.le)
    apply hb hw hm
    intro u hu
    apply le_trans _ (hYt u hu)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw₁
    change K*W₀ τ*u^p < |R w| at hw₁
    rw [abs_of_nonneg (hr w)] at hw₁
    by_contra hn
    have he' : Y w ≤ u := le_of_not_gt hn
    have := hY' w
    apply hw₁.not_ge
    rw [mul_right_comm K]
    unfold R
    gcongr
  · filter_upwards [he] with w hw g hg
    exact (hw.2 g hg y hy).distance
  · apply NormBound.mono _ (mul_le_mul_of_nonneg_right (le_max_right 1 D) ha.le)
    apply hb ha (measurable_gain _ _ _)
    intro u hu
    apply le_trans _ ((h τ ht y u hu).mono
      (mul_le_mul_of_nonneg_right hCK (exp_pos _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw₁ hw₂
    change K*A₀ τ*u^p < |gain τ g y w| at hw₁
    rw [mul_right_comm K] at hw₁
    exact hw₁.not_ge ((hw₂ g hg y hy).change.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCK (rpow_nonneg (zero_le_one.trans hu) _)) ha.le))

theorem moments (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (A T : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : Time, τ.val ≤ T → ∀ y : ℝ,
      (∀ g : Line, LipschitzWith A g → MemLp (gain τ g y) 2 (σ.prod ν : Measure Pair) ∧
        (∫ w, (gain τ g y w)^2 ∂(σ.prod ν : Measure Pair)) ≤ C*(A₀ τ)^2) ∧
      ∃ R : Pair → ℝ, Measurable R ∧ (∀ w, 0 ≤ R w) ∧
        Integrable R (σ.prod ν : Measure Pair) ∧
        (∫ w, R w ∂(σ.prod ν : Measure Pair)) ≤ C*W₀ τ ∧
        ∀ᵐ w ∂(σ.prod ν : Measure Pair), ∀ g : Line, LipschitzWith A g →
          ∀ x : ℝ, offer τ (addDrift g w) y y ≤ offer τ (addDrift g w) y x → |x-y| ≤ R w := by
  obtain ⟨C,hC,h⟩ := norms hρ hl A T (q := 2) (by norm_num) (by norm_num)
  refine ⟨C^2,one_le_pow₀ hC,fun τ ht y => ?_⟩
  obtain ⟨R,hm,hr,hR,hd,hg⟩ := h τ ht y
  refine ⟨fun g h₁ => ?_,R,hm,hr,hR.finite.integrable (by norm_num),?_,hd⟩
  · have hb := hg g h₁
    refine ⟨hb.finite,?_⟩
    have he := (hb.mul (r := 1) hb).mean le_rfl
    rw [← pow_two (C*A₀ τ),mul_pow] at he
    simp only [Pi.mul_apply,← pow_two] at he
    exact (le_abs_self _).trans he
  · exact (le_abs_self _).trans ((hR.mean (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by decide)) (hl.width_pos _).le))

end
end KPZ.Drift
