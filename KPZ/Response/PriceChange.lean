module

public import KPZ.Response.PriceArea
public import KPZ.Response.GapGain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks Intervals

namespace Experiment

open PriceArea
open scoped ENNReal

def priceChange (e : Experiment κ) (N : ℝ≥0) (b : ℝ) :=
  meanExcess (clocks N) (e.shifted - e.B.free) b -
  meanExcess (clocks N) (e.left - e.B.free) b

variable {e : Experiment κ} {b : ℝ}

theorem shifted_two (e : Experiment κ) (N : ℝ≥0) : MemLp e.shifted 2 (clocks N) :=
  memLp_pricedMax (fun i => flatLevel_two N (e.site i - 1)) e.nonempty e.reward

theorem left_two (e : Experiment κ) (N : ℝ≥0) : MemLp e.left 2 (clocks N) :=
  memLp_pricedMax (fun i => flatLevel_two N (e.site i)) e.nonempty e.reward

theorem right_two (e : Experiment κ) (N : ℝ≥0) : MemLp e.B.free 2 (clocks N) :=
  memLp_pricedMax (fun i => flatLevel_two N (e.B.site i)) e.B.nonempty e.B.reward

theorem shifted_mean (e : Experiment κ) (N : ℝ≥0) :
    (∫ ω, e.shifted ω ∂clocks N) = ∫ ω, e.left ω ∂clocks N := by
  rw [← integral_preserving (relabel_clocks (Equiv.addRight 1) N) e.measurable_shifted]
  simp [shifted,left,pricedMax,flatLevel,seed_shift]

theorem priceChange_integral (e : Experiment κ) (N : ℝ≥0) :
    Integrable (e.priceChange N) volume ∧
      (∫ b, e.priceChange N b) = e.response N := by
  have h₁ := mean_area (e.measurable_shifted.sub e.B.measurable_free)
    ((e.shifted_two N).sub (right_two e N))
  have h₂ := mean_area (e.measurable_left.sub e.B.measurable_free)
    ((e.left_two N).sub (right_two e N))
  refine ⟨h₁.1.sub h₂.1,?_⟩
  rw [response]
  unfold priceChange
  rw [integral_sub h₁.1 h₂.1,h₁.2,h₂.2]
  simp only [Pi.sub_apply,sub_div]

theorem priceChange_eq (he : e.Separated) (N : ℝ≥0) (b : ℝ) :
    e.priceChange N b = -(∫ p, totalJump (e.G b) p ∂law 0 N) := by
  obtain ⟨c,hc⟩ := e.G_controlled b
  have h₁ := (e.shifted_two N).integrable (by norm_num)
  have h₂ := (e.left_two N).integrable (by norm_num)
  have h₃ := (e.right_two N).integrable (by norm_num)
  have hg₁ := excess_integrable (e.measurable_shifted.sub e.B.measurable_free)
    (h₁.sub h₃) b
  have hg₂ := excess_integrable (e.measurable_left.sub e.B.measurable_free)
    (h₂.sub h₃) b
  unfold priceChange meanExcess
  rw [← integral_sub hg₁ hg₂,(hc.generator N).2,← integral_neg]
  by_cases hb : 0 ≤ b
  · apply integral_congr_ae
    filter_upwards [clocks_consistent N,finite_depth N] with ω hw hd
    rw [e.G_final b hw hd,G_initial he,PriceArea.max_eq,PriceArea.max_eq]
    simp only [Pi.sub_apply,ite_eq_left hb]
    ring
  · have hz : ∫ ω, e.shifted ω - e.left ω ∂clocks N = 0 := by
      rw [integral_sub h₁ h₂,shifted_mean,sub_self]
    rw [← add_zero (∫ ω, _ ∂clocks N), ← hz,← integral_add (hg₁.sub' hg₂) (h₁.sub' h₂)]
    apply integral_congr_ae
    filter_upwards [clocks_consistent N,finite_depth N] with ω hw hd
    rw [e.G_final b hw hd,G_initial he,PriceArea.max_eq,PriceArea.max_eq]
    simp only [Pi.sub_apply,ite_eq_right hb]
    ring

theorem priceChange_nonneg (he : e.Separated) (N : ℝ≥0) (ho : e.Ordinary b) :
    0 ≤ e.priceChange N b := by
  rw [priceChange_eq he,← integral_neg]
  apply integral_nonneg_of_ae
  filter_upwards [marked N] with p h
  change 0 ≤ -totalJump (e.G b) p
  rw [density_sum he h ho]
  exact tsum_nonneg fun z => e.density_nonneg z b p

theorem priceChange_density (he : e.Separated) (N : ℝ≥0) (ho : e.Ordinary b) :
    ENNReal.ofReal (e.priceChange N b) =
      ∫⁻ p, ∑' z, ENNReal.ofReal (e.density z b p) ∂law 0 N := by
  obtain ⟨c,hc⟩ := e.G_controlled b
  have hi := (hc.generator N).1.neg
  have hn : 0 ≤ᵐ[law 0 N] -totalJump (e.G b) := by
    filter_upwards [marked N] with p h
    change 0 ≤ -totalJump (e.G b) p
    rw [density_sum he h ho]
    exact tsum_nonneg fun _ => e.density_nonneg _ _ _
  rw [priceChange_eq he,← integral_neg]
  refine (ofReal_integral_eq_lintegral_ofReal hi hn).trans (lintegral_congr_ae ?_)
  filter_upwards [marked N] with p h
  simp only [Pi.neg_apply,density_sum he h ho,ENNReal.ofReal_tsum_of_nonneg
    (fun z => e.density_nonneg z b p) (e.density_summable h b)]

end Experiment

end Response

end
end KPZ
