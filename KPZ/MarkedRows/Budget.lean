module

public import KPZ.MarkedRows.Radii
public import KPZ.HeightMoments.Upper

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Real

variable {n : ℕ} {s : ℝ≥0} {ω : Sample n} {x : ℕ → ℤ} {R : Fin n → ℝ}
  {C D p A : ℝ} {Y : ℤ → Slice → ℝ}

theorem total_mean :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ n : ℕ, 1 ≤ n →
      Integrable (total s (n := n)) (grid s n) ∧
      (∫ ω, total s ω ∂grid s n) ≤ K*n := by
  obtain ⟨K,hK,h⟩ := HeightMoments.mean_upper
  refine ⟨K,hK,fun s hs n hn => ?_⟩
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have ht : s ≤ n*s := le_mul_of_one_le_left hs'.le (by exact_mod_cast hn)
  have hβ : beta (n*s) ≤ n * beta s := by
    have hp := NNReal.coe_pos.mpr hs'
    have hz := beta_ratio hs' ht
    rw [div_le_div_iff₀ (by positivity) (beta_pos _),NNReal.coe_mul,NNReal.coe_natCast] at hz
    apply le_of_mul_le_mul_left _ hp
    linarith only [hz]
  have hi := first_measure s (le_refl n)
  refine ⟨(hi.integrable_comp_of_integrable (Q0_integrable _ 0 0)).div_const _,?_⟩
  have hm : (∫ ω, Q0 (n*s) 0 0 ω ∂clocks (n*s)) ≤ K*beta (n*s) := by
    unfold Q0
    rw [integral_sub (integrable_const _) (score0_integrable _ _ _),integral_const,
      probReal_univ,one_smul]
    exact h _ (hs.trans ht) _ HeightMoments.vertical_range
  unfold total
  rw [integral_div,integral_preserving hi (measurable_Q0 _ _ _),div_le_iff₀ (beta_pos _)]
  exact hm.trans ((mul_le_mul_of_nonneg_left hβ hK.le).trans_eq (mul_assoc _ _ _).symm)

theorem budget_mean {K L : ℝ} {Z : Sample n → ℝ}
    (hC : 1 ≤ C) (hD : 1 ≤ D)
    (ht : Integrable (total s (n := n)) (grid s n))
    (ht' : (∫ ω, total s ω ∂grid s n) ≤ K*n)
    (hz : Integrable Z (grid s n)) (hz' : (∫ ω, Z ω ∂grid s n) ≤ L*n) :
    Integrable (budget s C D Z) (grid s n) ∧ (∫ ω, budget s C D Z ω ∂grid s n) ≤
      2*(1+C+(C+D)*K+(C^2+D^2)*L)*n := by
  have h₁ := ht.const_mul (C+D)
  have h₂ := hz.const_mul (C^2+D^2)
  have h₃ := (integrable_const (μ := grid s n) ((n:ℝ)*(1+C))).add h₁
  refine ⟨(h₃.add h₂).const_mul _,?_⟩
  unfold budget
  rw [integral_const_mul,integral_add (f := fun ω => n*(1+C)+(C+D)*total s ω) h₃ h₂,
    integral_add (integrable_const _) h₁,integral_const_mul (C+D),integral_const_mul (C^2+D^2),integral_const,
    probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left ht' (by linarith : 0 ≤ C+D),
    mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ C^2+D^2)]


theorem use_budget {F : Fin n → Sample n → ℝ} {G : Sample n → ℝ} {b : ℝ}
    (hf : ∀ i, Measurable (F i)) (hn : ∀ i ω, 1 ≤ F i ω)
    (hg : Integrable G (grid s n)) (he : (∫ ω, G ω ∂grid s n) ≤ b)
    (h : ∀ᵐ ω ∂grid s n, (∑ i, F i ω) ≤ G ω) :
    (∀ i, Integrable (F i) (grid s n)) ∧ (∑ i, ∫ ω, F i ω ∂grid s n) ≤ b := by
  have hi (i) : Integrable (F i) (grid s n) := by
    apply hg.mono' (hf i).aestronglyMeasurable
    filter_upwards [h] with ω hω
    rw [Real.norm_of_nonneg (zero_le_one.trans (hn _ _))]
    exact (Finset.single_le_sum (f := fun j => F j ω)
      (fun j _ => zero_le_one.trans (hn j ω)) (Finset.mem_univ i)).trans hω
  refine ⟨hi,?_⟩
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact (integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) hg h).trans he

end
end KPZ.MarkedRows
