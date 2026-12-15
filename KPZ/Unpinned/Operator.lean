module

public import KPZ.Unpinned.Reverse
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open Set
open scoped InnerProductSpace

abbrev Space (σ : LineLaw) := Lp ℝ 2 (law σ)

variable {U : Pair → Line}
  (hu : MeasurePreserving U ((law σ).prod (ν : Measure Passage)) (law σ))

def pull : Space σ →ₗᵢ[ℝ] Lp ℝ 2 ((law σ).prod (ν : Measure Passage)) :=
  Lp.compMeasurePreservingₗᵢ ℝ U hu

def step : Space σ →L[ℝ] Space σ :=
  (ContinuousLinearMap.adjoint (pull (ν := ν) (σ := σ)
    measurePreserving_fst).toContinuousLinearMap).comp (pull hu).toContinuousLinearMap

theorem step_norm : ‖step hu‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
    (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

theorem step_inner (a b : Space σ) :
    ⟪a,step hu b⟫_ℝ =
      ∫ w, a w.1 * b (U w) ∂(law σ).prod (ν : Measure Passage) := by
  rw [step,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving a (measurePreserving_fst
    (ν := (ν : Measure Passage))),Lp.coeFn_compMeasurePreserving b hu] with w hw hv
  rw [Real.inner_apply]
  exact congrArg₂ (· * ·) hw hv

include hu in
private theorem average_memLp (b : Space σ) :
    MemLp (fun x => ∫ F, b (U (x,F)) ∂(ν : Measure Passage)) 2 (law σ) := by
  have hm := (Lp.memLp b).comp_measurePreserving hu
  have he := hm.aestronglyMeasurable.integral_prod_right'
  apply (memLp_two_iff_integrable_sq he).mpr
  refine hm.integrable_sq.integral_prod_left.mono' (he.pow 2) ?_
  filter_upwards [hm.aestronglyMeasurable.prodMk_left,hm.integrable_sq.prod_right_ae]
    with x hx hi
  have hp := ((memLp_two_iff_integrable_sq hx).mpr hi).integrable (by norm_num)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Even.convexOn_pow (show Even 2 by decide) |>.map_integral_le
    ((continuous_id.pow 2).continuousOn) isClosed_univ (ae_of_all _ fun _ => mem_univ _) hp hi

theorem step_apply (b : Space σ) :
    step hu b =ᵐ[law σ] (fun x => ∫ F, b (U (x,F)) ∂(ν : Measure Passage)) := by
  have hb := average_memLp hu b
  suffices step hu b = hb.toLp _ by rw [this]; exact hb.coeFn_toLp
  apply ext_inner_left ℝ
  intro a
  have hi := ((Lp.memLp a).comp_measurePreserving (measurePreserving_fst
    (ν := (ν : Measure Passage)))).integrable_mul ((Lp.memLp b).comp_measurePreserving hu)
  rw [step_inner,integral_prod (fun w => a w.1 * b (U w)) hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hb.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,integral_const_mul]

theorem adjoint (h : Normalized σ ν) (ha : Flat.Adjoint σ ν) (τ : Time) :
    ContinuousLinearMap.adjoint (step (preserves h ha τ).1) = step (preserves h ha τ).2 := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro a b
  rw [real_inner_comm,step_inner,step_inner]
  have he := ((joint h ha τ).comp (((Lp.stronglyMeasurable a).measurable.comp measurable_fst).mul
    ((Lp.stronglyMeasurable b).measurable.comp measurable_snd))).integral_eq
  refine Eq.trans ?_ he.symm
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end
end KPZ.Unpinned
