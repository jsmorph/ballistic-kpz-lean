module

public import KPZ.Unpinned.Lift
public import KPZ.Exchange.Shift

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open Flat

def offset (r : ℝ) (w : Pair) : Pair := (add (w.1,r),w.2)

theorem shifted (hw : localized τ w) (r : ℝ) :
    Profiles.evolve τ (offset r w) = add (Profiles.evolve τ w,r) := by
  ext x
  exact Exchange.shift_evolve (g := add (w.1,r)) (c := r) (fun _ => rfl) hw x

theorem shifted_sign (r : ℝ) (w : Pair) :
    sign (offset r w) = offset (-r) (sign w) := by
  ext x <;> simp [offset,sign]
  ring

private theorem shifted_back (hw : localized τ (sign w)) (r : ℝ) :
    back τ (offset r w) = add (back τ w,r) := by
  rw [back,shifted_sign,shifted hw]
  ext x
  simp [back,add_comm]

private theorem ordinary (h : Normalized σ ν) (τ : Time) :
    ∀ᵐ w ∂(σ.prod ν : Measure Pair), localized τ w := by
  filter_upwards [Bracket.stable h τ] with w hw
  simpa [addDrift] using hw.linear 0

theorem full_local (h : Normalized σ ν) (τ : Time) :
    ∀ᵐ w ∂(law σ).prod (ν : Measure Passage), localized τ w := by
  rw [← (sample_law σ ν).map_eq,ae_map_iff (sample_law σ ν).measurable.aemeasurable
    (measurable_localized τ)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ordinary h τ)] with z hz
  exact Exchange.Shift.stable ⟨z.2,fun _ => rfl⟩ hz

theorem full_adjoint (h : Normalized σ ν) (ha : Adjoint σ ν) (τ : Time) :
    IdentDistrib (along τ) (against τ) ((law σ).prod (ν : Measure Passage))
      ((law σ).prod (ν : Measure Passage)) := by
  have hf := via (sample_law σ ν) (measurable_along τ)
  have hb := via (sample_law σ ν) (measurable_against τ)
  have hl := lift_adjoint ha τ
  refine hf.symm.trans ((IdentDistrib.of_ae_eq hf.aemeasurable_fst ?_).trans
    (hl.trans ((IdentDistrib.of_ae_eq hb.aemeasurable_fst ?_).symm.trans hb)))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ordinary h τ)] with z hz
    exact Prod.ext rfl (shifted hz z.2)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    ((sign_law h.brownian ν).quasiMeasurePreserving.ae (ordinary h τ))] with z hz
  exact Prod.ext (shifted_back hz z.2) rfl

theorem full_sign (h : Brownian.Law σ 2) (ν : FieldLaw) :
    MeasurePreserving sign ((law σ).prod (ν : Measure Passage))
      ((law σ).prod (ν : Measure Passage)) := by
  have hm := (sample_law σ ν).comp ((sign_law h ν).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ)))
  refine ⟨measurable_sign,?_⟩
  conv_lhs => rw [← (sample_law σ ν).map_eq,
    Measure.map_map measurable_sign (sample_law σ ν).measurable]
  refine (Measure.map_congr ?_).trans hm.map_eq
  exact ae_of_all _ fun z => shifted_sign z.2 z.1

end
end KPZ.Unpinned
