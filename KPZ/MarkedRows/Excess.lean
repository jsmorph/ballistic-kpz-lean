module

public import KPZ.MarkedRows.Fourth

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Gain Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {s : ℝ≥0} {a b u v p A C D E K L U δ ε : ℝ}

namespace Coupling

theorem square_bound {r x y : ℝ} (hr : 0 ≤ r) (h : r ≤ max (x-y) 0) :
    r^2 ≤ 2*(x^2+y^2) := by
  rcases le_total x y with hxy|hxy
  · rw [max_eq_right (sub_nonpos.mpr hxy)] at h
    rw [le_antisymm h hr,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  rw [max_eq_left (sub_nonneg.mpr hxy)] at h
  exact (pow_le_pow_left₀ hr h 2).trans (by nlinarith only [sq_nonneg (x+y)])

private theorem quarto {r x y b : ℝ} (hr : 0 ≤ r) (h : r ≤ max (x-y) 0) (hb : 0 < b) :
    r^2 ≤ b*(x^4+y^4)+2/b := by
  apply (square_bound hr h).trans
  rw [← sub_le_iff_le_add',le_div_iff₀ hb]
  linarith only [sq_nonneg (b*x^2-1),sq_nonneg (b*y^2-1)]

theorem excess {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ≥0, 1 ≤ s →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (W : Coupling μ s n) (B : Set Ω), MeasurableSet B → μ.real B ≤ η → ∀ i,
        ∃ F : Ω → ℝ, Integrable F μ ∧ (∀ ω, 0 ≤ F ω) ∧ (∫ ω, F ω ∂μ) ≤ a ∧
          ∀ ω ∈ B, W.increase i ω ^ 2 ≤ F ω := by
  obtain ⟨K,hK,h⟩ := value_fourth n hn
  let b := a/(4*K)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨a*b/4,by positivity,?_⟩
  intro s hs Ω _ μ _ W B hm ht i
  obtain ⟨h₁,h₁'⟩ := h s hs _ W.old_law
  obtain ⟨h₂,h₂'⟩ := h s hs _ (W.replace_law i)
  let G := B.indicator (fun _ => 2/b)
  have hg : Integrable G μ := (integrable_const _).indicator hm
  refine ⟨fun ω => b*(value s (W.replace i ω)^4+value s (W.old ω)^4)+G ω,
    ((h₂.add h₁).const_mul b).add hg,fun ω => ?_,?_,fun ω hw => ?_⟩
  · exact add_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) ω)
  · rw [integral_add (f := fun ω => b*(value s (W.replace i ω)^4+value s (W.old ω)^4))
      ((h₂.add h₁).const_mul b) hg,integral_const_mul,integral_add h₂ h₁,
      integral_indicator_const _ hm,smul_eq_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₂' h₁') hb.le)
      (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2/b))).trans_eq
    have he : a*b/4*(2/b) = a/2 := by field_simp;norm_num
    rw [he]
    unfold b
    field_simp
    ring
  · simp only [G,Set.indicator_of_mem hw]
    exact quarto (W.increase_nonneg _ _) le_rfl hb

end Coupling

end
end KPZ.MarkedRows
