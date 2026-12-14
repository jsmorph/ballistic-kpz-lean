module

public import KPZ.Response.Ends

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω} {ν : Measure Λ}
  {G G' D D' I O Z : Ω → ℝ} {A B δ ρ : ℝ}

theorem covariance_congr (hG : G =ᵐ[μ] G') (hD : D =ᵐ[μ] D') :
    covariance G D μ = covariance G' D' μ := by
  unfold covariance
  rw [integral_congr_ae hG,integral_congr_ae hD]
  apply integral_congr_ae
  filter_upwards [hG,hD] with ω hg hd
  rw [hg,hd]

theorem covariance_comp {f : Λ → Ω} (hf : MeasurePreserving f ν μ)
    (hG : AEStronglyMeasurable G μ) (hD : AEStronglyMeasurable D μ) :
    covariance (G ∘ f) (D ∘ f) ν = covariance G D μ := by
  rw [← hf.map_eq] at hG hD
  rw [← covariance_map hG hD hf.measurable.aemeasurable,hf.map_eq]

theorem NormBound.of_sub {p : ℝ≥0∞} (h : NormBound μ G p A) (he : NormBound μ (G-G') p δ)
    (hp : 1 ≤ p) : NormBound μ G' p (A+δ) := by
  simpa only [sub_sub_cancel] using h.sub he hp

variable [IsProbabilityMeasure μ]

theorem covariance_error_left (hG : MemLp G 2 μ) (he : NormBound μ (G-G') 2 δ)
    (hD : NormBound μ D 4 B) :
    |covariance G (D^2) μ - covariance G' (D^2) μ| ≤ 2*δ*B^2 := by
  have hG' : MemLp G' 2 μ := by simpa only [sub_sub_cancel] using hG.sub he.finite
  rw [← covariance_sub_left hG hG' hD.sq.finite]
  exact he.covariance hD.sq

theorem covariance_error_right (hG : NormBound μ G 2 A) (hD : NormBound μ D 4 B)
    (he : NormBound μ (D-D') 4 ρ) :
    |covariance G (D^2) μ - covariance G (D'^2) μ| ≤ 2*A*(ρ*(2*B+ρ)) := by
  have := holder_four
  have hD' := hD.of_sub he (by norm_num)
  rw [← covariance_sub_right hG.finite hD.sq.finite hD'.sq.finite,
    sq_sub_sq, mul_comm (D+D') (D-D'),two_mul B,add_assoc]
  exact hG.covariance (he.mul (hD.add hD' (by norm_num)))

/-- Error in (sr-ends) from replacing the middle gain and the two endpoint gains
by local functions.  The two independent pairs involve the localized variables. -/
theorem covariance_ends_error (hG : NormBound μ G 2 A)
    (hD : NormBound μ D 4 B) (hD' : NormBound μ D' 4 B)
    (heG : NormBound μ (G-G') 2 δ) (heD : NormBound μ (D'-(I+O+Z)) 4 ρ)
    (h : D = I+O) (hI : MemLp I 4 μ) (hO : MemLp O 4 μ) (hZ : MemLp Z 4 μ)
    (hi : IndepFun (fun ω => (G' ω,I ω)) Z μ)
    (ho : IndepFun G' (fun ω => (O ω,Z ω)) μ) (hz : (∫ ω, Z ω ∂μ) = 0) :
    |covariance G (D^2) μ - covariance G (D'^2) μ| ≤
      4*δ*B^2 + 2*(A+δ)*(ρ*(2*B+ρ)) := by
  subst D
  have hG' := hG.of_sub heG (by norm_num)
  have h₁ := covariance_error_left hG.finite heG hD
  have h₂ := covariance_error_left hG.finite heG hD'
  have h₃ := covariance_error_right hG' hD' heD
  rw [covariance_ends hG'.finite hI hO hZ hi ho hz] at h₃
  rw [abs_sub_comm] at h₁
  rw [abs_sub_comm]
  exact ((abs_sub_le _ _ _).trans (add_le_add h₂
    ((abs_sub_le _ _ _).trans (add_le_add h₃ h₁)))).trans_eq (by ring)

end Response

end
end KPZ
