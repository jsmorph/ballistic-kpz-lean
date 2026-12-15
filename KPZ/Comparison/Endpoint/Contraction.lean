module

public import KPZ.Comparison.Endpoint.Bounds
public import KPZ.Comparison.Endpoint.Cut

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {ρ : Timeline}

def Confined (b : Bool) (a : ℝ) (T t : ℝ≥0) (z : ℤ) (R : ℝ) (ρ : Timeline) :=
  ∀ y, Via b a T t 0 y z (beta t) ρ → Fields.radius t y ≤ R

theorem Confined.mono (h : Confined b a T t z E ρ) (he : E ≤ F) : Confined b a T t z F ρ :=
  fun y hy => (h y hy).trans he

theorem Bounds.radius_bound (h : Bounds b t c α E ω) (ht : 0 < t) (hc : 0 < c)
    (hy : reaches b ω 0 y) (hF : cost b t ω 0 y + E ≤ F*beta t) :
    Fields.radius t y ≤ 1 + F/lowerFactor c := by
  obtain ⟨hv,h₁⟩ := h.lower _ hy
  apply (radial_linear ht hv).trans
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (beta_pos _) (lowerFactor_pos hc),mul_comm]
  exact h₁.trans hF

theorem Bounds.contract (h : Bounds b t c α E ω)
    (hm : Bounds b (M*t) c α F η) (hb : Bounds b ((M+1)*t) c α G ξ)
    (ht : 0 < t) (hM : maxSpeed ≤ M) (hc : 0 < c)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t)
    (hy : reaches b ω 0 y)
    (hQ : cost b t ω 0 y + cost b (M*t) η y z ≤ cost b ((M+1)*t) ξ 0 z + r)
    (hD : 0 ≤ D) (hsum : E + F + G + r ≤ D * beta t) :
    Fields.radius t y ≤ Fields.radius ((M+1)*t) z / 2 + (1 + 2*D/lowerFactor c) := by
  have hd := lowerFactor_pos hc
  have hM' : (1:ℝ) ≤ M := maxSpeed_one.trans hM
  have h₀ : 0 < (M+1)*t := by positivity
  rcases le_or_gt (direction t y) (2*A*(|(z : ℝ)|/↑((M+1)*t))) with hz|hz
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [radius_eq,radius_eq,div_right_comm,div_div,
      div_le_div_iff₀ (angularWidth_pos ht)
        (mul_pos (by norm_num : (0:ℝ) < 2) (angularWidth_pos h₀))]
    rw [← direction_scale h₀] at hz
    linarith only [mul_le_mul_of_nonneg_right hz (angularWidth_pos h₀).le,
      mul_le_mul_of_nonneg_left hw (direction_nonneg ((M+1)*t) z)]
  obtain ⟨hv,hl⟩ := h.lower _ hy
  obtain ⟨hz',hy',hf,hg⟩ := hgap.shape ht hM hv hz.le
  have hz'' : |(z:ℝ)| ≤ (↑(M*t):ℝ) := by
    simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one] at hz' ⊢
    linarith only [hz',mul_le_mul_of_nonneg_right hM' t.coe_nonneg]
  have h₁ := (abs_le.mp (hb.precise.origin hz').2).2
  have h₂ := (abs_le.mp (hm.precise y z hy' hz'' hf).2).1
  have h₃ : radialCost t y / beta t ≤ 2*D / lowerFactor c := by
    rw [div_le_div_iff₀ (beta_pos _) hd]
    linarith only [h₁,h₂,hg,hl,hQ,hsum]
  exact (radial_linear ht hv).trans (le_add_of_nonneg_of_le
    (div_nonneg (radius_nonneg _ _) zero_le_two) (add_le_add le_rfl h₃))

theorem Confined.descend (ht : 0 < t) (ht' : (M+1)*t ≤ T) (hM : maxSpeed ≤ M)
    (hc : 0 < c) (hgap : GapEstimate M A α (lowerFactor c))
    (hw : 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t)
    (hD : 0 ≤ D) (hsum : E+F+G+beta t ≤ D*beta t)
    (b : Bool) (a : ℝ) (z : ℤ) (R : ℝ) :
    ∀ᵐ ρ ∂process,
      Bounds b t c α E (piece b a t ρ) →
      Bounds b (M*t) c α F (piece b (a+t) (M*t) ρ) →
      Bounds b ((M+1)*t) c α G (piece b a ((M+1)*t) ρ) →
      Confined b a T ((M+1)*t) z R ρ →
      Confined b a T t z (R/2 + (1+2*D/lowerFactor c)) ρ := by
  have ht₀ : t ≤ (M+1)*t := le_mul_of_one_le_left ht.le (by simp)
  filter_upwards [extend b a ht₀ ht'] with ρ he h hm hb hr y hy
  obtain ⟨w,h₁,h₂⟩ := he _ _ _ _ hy
  have hh := hr w (h₁.mono (beta_mono ht ht₀))
  have hQ := h₂.bound
  rw [show (M+1)*t-t = M*t by rw [add_mul,one_mul,add_tsub_cancel_right]] at hQ
  exact (h.contract hm hb ht hM hc hgap hw hy.first hQ hD hsum).trans
    (add_le_add (div_le_div_of_nonneg_right hh zero_le_two) le_rfl)

end
end KPZ.Comparison.Endpoint
