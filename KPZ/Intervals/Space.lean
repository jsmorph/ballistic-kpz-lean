module

public import KPZ.Intervals.Time

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile}

structure SpatialSymmetry where
  site : ℤ ≃ ℤ
  slope : Profile → Profile
  gradient_eq (f : Profile) : gradient (f ∘ site) = slope (gradient f)
  flow_eq (f : Profile) (ω : Slice) : flow (f ∘ site) (relabel site ω) = flow f ω ∘ site
  law {π : ProbabilityMeasure Profile} : StationarySlopes π →
    MeasurePreserving slope (π : Measure Profile) (π : Measure Profile)

def translation (a : ℤ) : SpatialSymmetry where
  site := Equiv.addRight a
  slope := shift a
  gradient_eq f := by
    funext x
    simp [gradient,shift,show x-1+a=x+a-1 by omega]
  flow_eq f ω := flow_shift f ω a
  law h := h.translation a

def reflection (a : ℤ) : SpatialSymmetry where
  site := Equiv.subLeft a
  slope := reflect a
  gradient_eq f := by
    funext x
    simp [gradient,reflect,show a-(x-1)=a-x+1 by omega]
  flow_eq f ω := flow_reflect f ω a
  law h := h.reflection a

variable (e : SpatialSymmetry)

theorem SpatialSymmetry.gradient_pin_eq (y : Profile) :
    gradient (pin y ∘ e.site) = e.slope y := by
  rw [e.gradient_eq,gradient_pin]

theorem SpatialSymmetry.pin_eq (y : Profile) (x : ℤ) :
    pin (e.slope y) x = pin y (e.site x) - pin y (e.site 0) := by
  rw [← e.gradient_pin_eq,pin_gradient]
  rfl

theorem SpatialSymmetry.advance_eq {ω : Slice} (h : Regular (relabel e.site ω)) (y : Profile) :
    advance (e.slope y) (relabel e.site ω) = e.slope (advance y ω) := by
  rw [← e.gradient_pin_eq,advance_gradient h,e.flow_eq,e.gradient_eq,advance]

theorem SpatialSymmetry.rise_eq {ω : Slice} (h : Regular (relabel e.site ω))
    (x : ℤ) (y : Profile) :
    rise x (e.slope y) (relabel e.site ω) = rise (e.site x) y ω := by
  rw [← e.gradient_pin_eq,rise_gradient h,e.flow_eq,rise,Int.cast_sub]
  rfl

def moveSpace (z : Trajectory) : Trajectory :=
  fun q => (e.slope (z q).1,relabel e.site (z q).2)

@[fun_prop] theorem measurable_moveSpace : Measurable (moveSpace e) := by
  have hs : Measurable e.slope := by
    rw [show e.slope = fun y => gradient (pin y ∘ e.site) from
      funext fun y => (e.gradient_pin_eq y).symm]
    exact continuous_gradient.measurable.comp (Measurable.of_eval fun _ =>
      (measurable_pi_apply _).comp continuous_pin.measurable)
  exact Measurable.of_eval fun q =>
    (hs.comp (measurable_pi_apply q).fst).prodMk
      ((relabel_clocks e.site 0).measurable.comp (measurable_pi_apply q).snd)

theorem moveSpace_law (hπ : StationarySlopes π) :
    MeasurePreserving (moveSpace e) (joint hπ) (joint hπ) := by
  refine ⟨measurable_moveSpace e,IsProjectiveLimit.unique ?_ (joint_limit hπ)⟩
  intro J
  let a := first (endpoints J)
  have hm := J.measurable_restrict.comp (measurable_moveSpace e)
  have hu : ∀ z w : Trajectory, (∀ q ∈ J, z q = w q) →
      (J.restrict ∘ moveSpace e) z = (J.restrict ∘ moveSpace e) w := by
    intro z w h
    funext q
    simp only [Function.comp_apply,Finset.restrict,moveSpace,h _ q.property]
  rw [Measure.map_map J.measurable_restrict (measurable_moveSpace e),
    joint_map hπ (first_le _) hm hu]
  have hp : MeasurePreserving (Prod.map e.slope (spaceMap e.site)) (initial π) (initial π) :=
    (e.law hπ).prod (spaceMap_law e.site)
  have hq : MeasurePreserving (J.restrict ∘ sample a) (initial π) (jointMarginal π J) :=
    ⟨J.measurable_restrict.comp (measurable_sample _),rfl⟩
  have hs : ∀ᵐ ρ ∂process, ∀ q : J, Regular (relabel e.site (ρ (a,q.val.1))) :=
    ae_all_iff.mpr fun q =>
      (spaceMap_law e.site).quasiMeasurePreserving.ae (clock_regular a q.val.1)
  rw [← (hq.comp hp).map_eq]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with p h
  exact funext fun q => Prod.ext (e.advance_eq (h q) p.1).symm rfl

theorem increase_moveSpace (hπ : StationarySlopes π) (a b : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ x, increase a b x (moveSpace e z) = increase a b (e.site x) z := by
  filter_upwards [(moveSpace_law e hπ).quasiMeasurePreserving.ae (noise_regular hπ a b)]
    with z h
  exact fun x => e.rise_eq (ω := noise z (a,b)) h x (state a z)

theorem H_moveSpace (hπ : StationarySlopes π) (t : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ x, H t x (moveSpace e z) = H t (e.site x) z - H 0 (e.site 0) z := by
  filter_upwards [increase_moveSpace e hπ 0 t,increase_moveSpace e hπ t 0,
    H_signed hπ 0 t] with z h1 h2 hs
  intro x
  have he : state t (moveSpace e z) = e.slope (state t z) := rfl
  rw [H,level,h1,h2,he,e.pin_eq,Int.cast_sub]
  have hx := H_spatial t (e.site 0) (e.site x) z
  have ht := hs (e.site 0)
  rw [sub_zero] at ht
  linarith

theorem increment_moveSpace (hπ : StationarySlopes π) (a b : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ x y, H b y (moveSpace e z) - H a x (moveSpace e z) =
      H b (e.site y) z - H a (e.site x) z := by
  filter_upwards [H_moveSpace e hπ a,H_moveSpace e hπ b] with z h1 h2
  intro x y
  rw [h1,h2,sub_sub_sub_cancel_right]

end
end KPZ.Intervals
