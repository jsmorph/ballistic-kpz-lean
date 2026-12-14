module

public import KPZ.Approach

@[expose] public section

namespace KPZ.Approach

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {b m M η : ℝ}

theorem one_sided (hb : |b| < 1) (hm : m = slopePlus b ∨ m = slopeMinus b)
    {e : ℝ} (he : 0 < e) :
    ∃ σ δ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < δ ∧
      ∀ h : ℝ, 0 < σ*h → |h| < δ → |profile (b+h) - profile b - m*h| ≤ e*|h| := by
  rcases hm with rfl|rfl
  · obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((contact_right hb).def he))
    refine ⟨1,δ,Or.inl rfl,hδ,fun x hx hl => ?_⟩
    simpa only [norm_eq_abs] using h (y := x) (by simpa [Real.dist_eq] using hl)
      (by simpa using hx)
  · obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((contact_left hb).def he))
    refine ⟨-1,δ,Or.inr rfl,hδ,fun x hx hl => ?_⟩
    simpa only [norm_eq_abs] using h (y := x) (by simpa [Real.dist_eq] using hl)
      (by simpa using hx)

theorem tangent (hb : |b| < 1) (hm : m = slopePlus b ∨ m = slopeMinus b)
    (hM : 0 < M) (hη : 0 < η) :
    ∃ (σ q : ℝ) (D : ℕ), (σ = 1 ∨ σ = -1) ∧ q < 1 ∧ 2 ≤ D ∧
      ∀ y t u : ℝ, 0 < u → D*u ≤ 2*t → 0 < σ*(y-b*t) → |y-b*t| ≤ M*u →
        |y| ≤ q*t ∧ (profile b-m*b)*t + m*y - η*u/2 ≤ scoreShape y t := by
  obtain ⟨q,hbq,hq⟩ := exists_between hb
  obtain ⟨σ,δ,hσ,hδ,h⟩ := one_sided hb hm
    (show 0 < η/(2*M) by positivity)
  have hd := lt_min hδ (sub_pos.mpr hbq)
  obtain ⟨D,hD⟩ := exists_nat_gt (max 2 (2*M / min δ (q-|b|)))
  obtain ⟨hD₁,hD₂⟩ := max_lt_iff.mp hD
  refine ⟨σ,q,D,hσ,hq,by exact_mod_cast hD₁.le,?_⟩
  intro y t u hu ht hy hsize
  have ht' : 0 < t := by nlinarith
  have hu' : |y/t-b| < min δ (q-|b|) := by
    rw [div_sub' ht'.ne',mul_comm t b,abs_div,abs_of_pos ht',div_lt_iff₀ ht']
    have he := (div_lt_iff₀ hd).mp hD₂
    linarith [mul_lt_mul_of_pos_right he hu, mul_le_mul_of_nonneg_right ht hd.le]
  have hs : 0 < σ*(y/t-b) := by
    rw [div_sub' ht'.ne',mul_comm t b,← mul_div_assoc]
    exact div_pos hy ht'
  have hp := h _ hs (hu'.trans_le (min_le_left _ _))
  have hclose := hu'.trans_le (min_le_right _ _)
  constructor
  · have hl : |y/t| ≤ q := by linarith [abs_sub_abs_le_abs_sub (y/t) b]
    rwa [abs_div,abs_of_pos ht',div_le_iff₀ ht'] at hl
  · rw [add_sub_cancel] at hp
    have he := mul_le_mul_of_nonneg_right (abs_le.mp hp).1 ht'.le
    have heu : (y/t-b)*t = y-b*t := by field_simp
    have he' : |y/t-b| * t = |y-b*t| := by
      rw [← heu,abs_mul,abs_of_pos ht']
    rw [neg_mul,mul_assoc,he',sub_mul,mul_assoc,heu] at he
    have htgt : η/(2*M) * |y-b*t| ≤ η*u/2 := by
      apply (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ η/(2*M))).trans
      exact le_of_eq (by field_simp)
    unfold scoreShape
    linarith

end
end KPZ.Approach
