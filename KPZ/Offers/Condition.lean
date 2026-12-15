module

public import KPZ.Offers.Gate

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Diameter

private theorem push_linear {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ≥0∞}
    (h : ∀ x, f x ≤ ENNReal.ofReal A + ENNReal.ofReal D * g x) :
    (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal A + ENNReal.ofReal D * (∫⁻ x, g x ∂μ) := by
  apply (lintegral_mono h).trans
  rw [lintegral_add_left measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp

theorem three_weighted (B : Box) (a t b : ℝ≥0) {E F : Set Triple} (hA : 0 ≤ A)
    (hD : 0 ≤ D) (h : ∀ x y : History, (historyLaw B t).real {s | (x,s,y) ∈ E} ≤
      A + D*(historyLaw B t).real {s | (x,s,y) ∈ F}) :
    let μ := (historyLaw B a).prod ((historyLaw B t).prod (historyLaw B b))
    μ.real E ≤ A + D*μ.real F := by
  dsimp only
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hA (mul_nonneg hD measureReal_nonneg)),
    ENNReal.ofReal_add hA (mul_nonneg hD measureReal_nonneg), ENNReal.ofReal_mul hD,
    ofReal_measureReal,ofReal_measureReal,
    Measure.prod_apply (Set.to_countable E).measurableSet,
    Measure.prod_apply (Set.to_countable F).measurableSet]
  apply push_linear
  intro x
  rw [Measure.prod_apply_symm (Set.to_countable _).measurableSet,
    Measure.prod_apply_symm (Set.to_countable _).measurableSet]
  apply push_linear
  intro y
  have hh := ENNReal.ofReal_le_ofReal (h x y)
  rw [ENNReal.ofReal_add hA (mul_nonneg hD measureReal_nonneg), ENNReal.ofReal_mul hD,
    ofReal_measureReal,ofReal_measureReal] at hh
  exact hh

private theorem eventual_lower {U : Set Timeline} {E : Box → Set Timeline}
    (he : ∀ᵐ ξ ∂process, ξ ∈ U → ∀ᶠ B : Box in atTop, ξ ∈ E B) (h : 0 < u) :
    ∀ᶠ B : Box in atTop, process.real U ≤ process.real (E B) + u := by
  by_contra! hn
  choose f hf hg using frequently_atTop.mp hn
  have hh : process.real U ≤ process.real U - u := by
    apply eventual_bound (V := fun B => E (f B))
    · exact Eventually.of_forall fun B => (lt_sub_iff_add_lt.mpr (hg B)).le
    filter_upwards [he] with ξ hξ hU
    obtain ⟨B,hB⟩ := eventually_atTop.mp (hξ hU)
    exact eventually_atTop.mpr ⟨B, fun C hC => hB (f C) (hC.trans (hf _))⟩
  linarith

theorem bound_limit {U V : Set Timeline} {E F : Box → Set Timeline} (hD : 0 ≤ D)
    (h : ∀ᶠ B : Box in atTop, process.real (E B) ≤ A + D*process.real (F B))
    (he : ∀ᵐ ξ ∂process, ξ ∈ U → ∀ᶠ B : Box in atTop, ξ ∈ E B)
    (hf : ∀ᵐ ξ ∂process, ξ ∈ Vᶜ → ∀ᶠ B : Box in atTop, ξ ∈ (F B)ᶜ)
    (hV : MeasurableSet V) (hF : ∀ B, MeasurableSet (F B)) :
    process.real U ≤ A + D*process.real V := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply eventual_bound _ he
  filter_upwards [h,eventual_lower (E := fun B => (F B)ᶜ) hf
    (show 0 < ε/(D+1) by positivity)] with B hB hC
  rw [probReal_compl_eq_one_sub (hF _),probReal_compl_eq_one_sub hV] at hC
  have hp : D*(ε/(D+1)) ≤ ε := by
    apply le_trans (mul_le_mul_of_nonneg_right (show D ≤ D+1 by linarith)
      (show 0 ≤ ε/(D+1) by positivity))
    rw [mul_div_cancel₀ _ (show D+1 ≠ 0 by positivity)]
  linarith only [hB,hp,mul_le_mul_of_nonneg_left hC hD]

end
end KPZ.Offers
