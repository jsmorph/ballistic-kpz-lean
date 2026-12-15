module

public import KPZ.Response.LocalCondition
public import KPZ.Response.RefinedReads

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

/-- A local addition of clocks with exact conditional output law. -/
structure Addition (S : Set Tile) (A : Set Input) where
  act : Input × Noise → Input
  localLaw : MeasurePreserving act (law.prod noiseLaw) (ProbabilityTheory.cond law A)
  support : ∀ y z, Set.EqOn y (act (y,z)) Sᶜ
  reads : ∀ ⦃y w⦄, Set.EqOn y w S → ∀ z, Set.EqOn (act (y,z)) (act (w,z)) S
  order : ∀ᵐ p ∂law.prod noiseLaw, p.1 ≤ act p

namespace Addition

variable {A : Set Input} {S : Set Tile}

theorem exists_of_increasing (hm : MeasurableSet A) (hd : Depends S A)
    (hi : Increasing A) (hp : law A ≠ 0) : Nonempty (Addition S A) := by
  obtain ⟨g,hg,hs,hr,ho⟩ := local_condition hm hd hi hp
  exact ⟨g,hg,hs,hr,ho⟩

variable (a : Addition S A)

@[fun_prop] theorem measurable : Measurable a.act := a.localLaw.measurable

theorem density (hp : law A ≠ 0) :
    (law.prod noiseLaw).map a.act ≤ ENNReal.ofReal (law.real A)⁻¹ • law := by
  rw [a.localLaw.map_eq,ProbabilityTheory.cond,Measure.real,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hp (measure_ne_top _ _)),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact Measure.le_iff'.mpr fun _ => mul_le_mul_right (Measure.restrict_le_self _) _

theorem success (hm : MeasurableSet A) : ∀ᵐ p ∂law.prod noiseLaw, a.act p ∈ A := by
  apply a.localLaw.quasiMeasurePreserving.ae
  rw [ae_iff,ProbabilityTheory.cond,smul_apply,ae_iff.mp (ae_restrict_mem hm),smul_zero]

theorem ordered : ∀ᵐ p ∂law.prod noiseLaw,
    ∀ s t B, (read p.1 s t B).Sublist (read (a.act p) s t B) := by
  have hs : MeasurePreserving Prod.fst (law.prod noiseLaw) law := measurePreserving_fst
  have hr : ∀ᵐ y ∂ProbabilityTheory.cond law A, Regular y :=
    cond_absolutelyContinuous.ae_le regular
  filter_upwards [a.order,hs.quasiMeasurePreserving.ae regular,
    a.localLaw.quasiMeasurePreserving.ae hr] with _ ho h₁ h₂
  exact h₁.read_sublist h₂ ho

end Addition

end Coordinates

end Response

end
end KPZ
