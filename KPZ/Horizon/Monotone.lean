module

public import KPZ.Stationary.Order

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Geodesics Profiles KPZDirectedLandscape Intrinsic Drift Set

variable {f : Line} {p q η : ℝ} {F : Passage}

theorem monotone (h : Monge F) (hc : Free.Coercive η (Laws.reverseField F)) (hη : 0 < η)
    (hf : Sublinear f) (hpq : p ≤ q) (s : Time) :
    Monotone fun y => TiltLaw.output s (linearDrift q) (f,F) y -
      TiltLaw.output s (linearDrift p) (f,F) y := by
  intro y z hyz
  have hl (a : ℝ) : localized s (f + linearDrift a,F) :=
    Stationary.localization (p := a) hc hη (by simpa using hf) s
  obtain ⟨x,hx⟩ := ((hl p).maximizes z).1
  obtain ⟨u,hu⟩ := ((hl q).maximizes y).1
  simp only [TiltLaw.output,addDrift,update_eval]
  rcases le_total x u with hxu|hux
  · linarith only [Stationary.increments h hyz (hl p) (hl q) hx hu hxu]
  have hi := ((hl p).maximizes y).2 (mem_range_self u)
  have hj := ((hl q).maximizes z).2 (mem_range_self x)
  simp only [offer,ContinuousMap.add_apply,linearDrift_apply] at hx hu hi hj
  linarith only [hi,hj,hx,hu,mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hux)]

end
end KPZ.Horizon
