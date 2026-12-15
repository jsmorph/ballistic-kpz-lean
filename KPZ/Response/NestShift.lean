module

public import KPZ.Response.GeometryField
public import KPZ.Response.AnnulusTheorem
public import KPZ.Response.ReadoutMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Annulus

def recenter (c : Center) (y : Input) :=
  observe (timeShift c.2 (around c.1 y))

theorem recenter_law (c : Center) : MeasurePreserving (recenter c) law law :=
  observe_law.comp ((timeShift_law _).comp (around_law _))

def Relates (c : Center) (x y : Input) (S : Set ℝ) :=
  ∀ a ∈ S, ∀ b ∈ S, read x (a+c.2) (b+c.2) = field c.1 y (a,b)

theorem recenter_read (c : Center) (a b : ℝ) :
    ∀ᵐ x ∂law, read x (a+c.2) (b+c.2) = field c.1 (recenter c x) (a,b) := by
  filter_upwards [((timeShift_law _).comp (around_law c.1)).quasiMeasurePreserving.ae
    (read_observe a b)] with x hx
  change read (recenter c x) a b =
    relabel (Equiv.addRight c.1) (read x (a+c.2) (b+c.2)) at hx
  funext B
  change _ = (read (recenter c x) a b (boxes (Equiv.addRight c.1).symm B)).map
    (Equiv.addRight c.1)
  rw [hx,relabel,List.map_map]
  have he : boxes (Equiv.addRight c.1).symm = (boxes (Equiv.addRight c.1)).symm := rfl
  rw [he,Equiv.apply_symm_apply]
  simp

theorem relates (c : Center) {S : Set ℝ} (hs : S.Countable) :
    ∀ᵐ x ∂law, Relates c x (recenter c x) S :=
  (ae_ball_iff hs).mpr fun a _ => (ae_ball_iff hs).mpr fun b _ => recenter_read c a b

theorem recenter_split (c : Center) (N : ℝ≥0) :
    ∀ᵐ x ∂law, split N c.2 x = cuts N (c,recenter c x) := by
  filter_upwards [recenter_read c (-c.2) 0,recenter_read c 0 ((N:ℝ)-c.2)] with x h₁ h₂
  simp only [neg_add_cancel,zero_add,sub_add_cancel] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem recenter_indicator (e : Experiment) (N : ℝ≥0) (c : Center)
    {E : Set Sample} (he : MeasurableSet E) :
    (∫⁻ y, E.indicator (density e N) (c,y) ∂law) =
    ∫⁻ x, {u | (c,recenter c u) ∈ E}.indicator (fun y => Annulus.weight e N c.1 y c.2) x ∂law := by
  have hm : Measurable (fun y => E.indicator (density e N) (c,y)) := ((density_measurable e N).indicator he).comp
    (measurable_const (a := c) |>.prodMk (measurable_id (α := Input)))
  rw [← (recenter_law c).lintegral_comp hm]
  refine lintegral_congr_ae ?_
  filter_upwards [recenter_split c N] with x hx
  simp [Set.indicator,density,site,Annulus.weight,hx]

end Nest

end Coordinates

end Response

end
end KPZ
