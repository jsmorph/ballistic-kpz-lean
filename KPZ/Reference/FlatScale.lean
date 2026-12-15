module

public import KPZ.Reference.Flat

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}

def fluctuation (m : ℕ) (z : Environment) := flat m z / cubeScale (4*m)

def ratio (h : ℝ) (n : ℕ) := ((half h n:ℝ)/n^3/2)^(1/3:ℝ)

def FlatLimit (μ : ProbabilityMeasure ℝ) :=
  TendstoInDistribution fluctuation atTop id (fun _ => field) (μ : Measure ℝ)

theorem half_atTop {h : ℝ} (hh : 0 < h) : Tendsto (half h) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (half_pos hh))

theorem ratio_limit {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (ratio T) atTop (𝓝 ((cubeScale 4)⁻¹*cubeScale T)) := by
  have ht := ((half_limit (show 0 ≤ (T:ℝ) by positivity)).div_const 2).rpow_const
    (p := 1/3) (Or.inr (by norm_num))
  have h₄ := cubeScale_pos (by norm_num : (0:ℝ≥0) < 4)
  have h := cubeScale_pos hT
  have he : ((T:ℝ)/2/2)^(1/3:ℝ) = (cubeScale 4)⁻¹*cubeScale T := by
    rw [← pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0),
      ← Real.rpow_mul_natCast (by positivity),mul_pow,inv_pow,cubeScale_cube,cubeScale_cube]
    norm_num
    ring
  rw [he] at ht
  exact ht

theorem rescale (h : ℝ) (n : ℕ) (z : Environment) :
    ratio h n * fluctuation (half h n) z = scaledFlat h n z := by
  rcases (half h n).eq_zero_or_pos with he|he
  · simp [ratio,fluctuation,scaledFlat,he,flat,ascend]
  have h₀ := cubeScale_pos (show 0 < (4:ℝ≥0)*half h n by positivity)
  have hr : ratio h n = cubeScale (4*half h n)/(2*n) := by
    unfold ratio
    rw [← pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0),
      ← Real.rpow_mul_natCast (by positivity),div_pow,cubeScale_cube]
    norm_num
    ring
  rw [hr,fluctuation,scaledFlat,div_mul_div_comm,mul_div_mul_comm]
  field_simp


variable {μ : ProbabilityMeasure ℝ}

theorem FlatLimit.scaled (hf : FlatLimit μ) {T : ℝ≥0} (hT : 0 < T) :
    TendstoInDistribution (scaledFlat T) atTop (fun x => (cubeScale 4)⁻¹*cubeScale T*x)
      (fun _ => field) (μ : Measure ℝ) := by
  have hl : TendstoInDistribution (fun n => fluctuation (half T n)) atTop id
      (fun _ => field) (μ : Measure ℝ) := by
    exact ⟨fun n => hf.forall_aemeasurable _,hf.aemeasurable_limit,
      hf.tendsto.comp (half_atTop (NNReal.coe_pos.mpr hT))⟩
  have hs : TendstoInMeasure field (fun n _ => ratio T n) atTop
      (fun _ => (cubeScale 4)⁻¹*cubeScale T) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => ratio_limit hT)
  have hv := hl.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun w : ℝ × ℝ => w.2*w.1) (by fun_prop) hs (fun _ => aemeasurable_const)
  exact hv.congr (fun n => ae_of_all _ (rescale T n)) EventuallyEq.rfl

theorem Approximation.realizes (ha : Approximation Q) (hs : Flat.Growth σ)
    (hn : Normalized σ Q) (hf : FlatLimit μ) :
    Slabs.Realizes Q μ (cubeScale 4)⁻¹ := by
  intro T hT
  obtain ⟨κ,hκ,hv⟩ := ha.flat hs hn ⟨T,hT⟩
  have hl := hf.scaled hT
  have hu : TendstoInDistribution (fun n => scaledFlat T (κ n)) atTop
      (fun x => (cubeScale 4)⁻¹*cubeScale T*x) (fun _ => field) (μ : Measure ℝ) :=
    ⟨fun n => hl.forall_aemeasurable _,hl.aemeasurable_limit,hl.tendsto.comp hκ⟩
  exact ⟨hv.aemeasurable_limit,hu.aemeasurable_limit,tendstoInDistribution_unique _ hv hu⟩

end
end KPZ.Reference
