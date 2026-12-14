module

public import KPZ.Equilibrium.Dynamics

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def shift (a : ℤ) (y : Profile) (i : ℤ) := y (i+a)

def reflect (a : ℤ) (y : Profile) (i : ℤ) := -y (a-i+1)

@[fun_prop] theorem continuous_shift (a : ℤ) : Continuous (shift a) :=
  continuous_pi fun _ => continuous_apply _

@[fun_prop] theorem continuous_reflect (a : ℤ) : Continuous (reflect a) :=
  continuous_pi fun _ => (continuous_apply _).neg

theorem evolve_shift (r : History) (a : ℤ) (f : Profile) :
    evolve 1 (shift a f) (r.map (Equiv.addRight a).symm) = shift a (evolve 1 f r) := by
  induction r generalizing f with
  | nil => rfl
  | cons i r ih =>
    have he : deposit 1 (shift a f) ((Equiv.addRight a).symm i) = shift a (deposit 1 f i) := by
      funext j
      simp only [shift,deposit,Equiv.symm_apply_eq,Equiv.coe_addRight]
      rw [show j-1+a=j+a-1 by omega,show j+1+a=j+a+1 by omega]
    exact (congrArg (fun g => evolve 1 g (r.map (Equiv.addRight a).symm)) he).trans
      (ih (deposit 1 f i))

theorem evolve_reflect (r : History) (a : ℤ) (f : Profile) :
    evolve 1 (fun i => f (a-i)) (r.map (Equiv.subLeft a).symm) =
      fun i => evolve 1 f r (a-i) := by
  induction r generalizing f with
  | nil => rfl
  | cons i r ih =>
    have he : deposit 1 (fun j => f (a-j)) ((Equiv.subLeft a).symm i) =
        fun j => deposit 1 f i (a-j) := by
      funext j
      simp only [deposit,Equiv.symm_apply_eq,Equiv.subLeft_apply]
      rw [show a-(j-1)=a-j+1 by omega,show a-(j+1)=a-j-1 by omega]
      split <;> omega
    exact (congrArg (fun g => evolve 1 g (r.map (Equiv.subLeft a).symm)) he).trans
      (ih (deposit 1 f i))

theorem flow_shift (f : Profile) (ω : Slice) (a : ℤ) :
    flow (shift a f) (relabel (Equiv.addRight a) ω) = shift a (flow f ω) := by
  funext i
  unfold flow relabel
  simp_rw [evolve_shift]
  exact (boxes (Equiv.addRight a)).iSup_comp (g := fun B => evolve 1 f (ω B) (i+a))

theorem flow_reflect (f : Profile) (ω : Slice) (a : ℤ) :
    flow (fun j => f (a-j)) (relabel (Equiv.subLeft a) ω) = fun j => flow f ω (a-j) := by
  funext i
  unfold flow relabel
  simp_rw [evolve_reflect]
  exact (boxes (Equiv.subLeft a)).iSup_comp (g := fun B => evolve 1 f (ω B) (a-i))

theorem slopes_shift (a : ℤ) (ω : Slice) :
    slopes (relabel (Equiv.addRight a) ω) = shift a (slopes ω) := by
  change gradient (flow (shift a 0) _) = _
  rw [flow_shift]
  funext i
  simp only [gradient,shift,slopes,show i-1+a=i+a-1 by omega]

theorem slopes_reflect (a : ℤ) (ω : Slice) :
    slopes (relabel (Equiv.subLeft a) ω) = reflect a (slopes ω) := by
  have he : flow 0 (relabel (Equiv.subLeft a) ω) = fun j => flow 0 ω (a-j) :=
    flow_reflect 0 ω a
  rw [slopes,he]
  funext i
  simp only [gradient,reflect,slopes,show a-(i-1)=a-i+1 by omega,add_sub_cancel_right,neg_sub]

def flatLaw (t : ℝ≥0) := (clocks t).map slopes

instance (t : ℝ≥0) : IsProbabilityMeasure (flatLaw t) :=
  ⟨by rw [flatLaw,Measure.map_apply measurable_slopes MeasurableSet.univ,Set.preimage_univ,
    measure_univ]⟩

theorem flat_preserving (t : ℝ≥0) : MeasurePreserving slopes (clocks t) (flatLaw t) :=
  ⟨measurable_slopes,rfl⟩

theorem flat_shift (t : ℝ≥0) (a : ℤ) : MeasurePreserving (shift a) (flatLaw t) (flatLaw t) := by
  refine ⟨(continuous_shift a).measurable,?_⟩
  rw [flatLaw,Measure.map_map (continuous_shift a).measurable measurable_slopes]
  have he : shift a ∘ slopes = slopes ∘ relabel (Equiv.addRight a) := funext fun ω =>
    (slopes_shift a ω).symm
  rw [he]
  exact ((flat_preserving t).comp (relabel_clocks _ t)).map_eq

theorem flat_reflect (t : ℝ≥0) (a : ℤ) : MeasurePreserving (reflect a) (flatLaw t) (flatLaw t) := by
  refine ⟨(continuous_reflect a).measurable,?_⟩
  rw [flatLaw,Measure.map_map (continuous_reflect a).measurable measurable_slopes]
  have he : reflect a ∘ slopes = slopes ∘ relabel (Equiv.subLeft a) := funext fun ω =>
    (slopes_reflect a ω).symm
  rw [he]
  exact ((flat_preserving t).comp (relabel_clocks _ t)).map_eq

theorem flat_advance (s t : ℝ≥0) :
    MeasurePreserving (fun p : Profile × Slice => advance p.1 p.2)
      ((flatLaw s).prod (clocks t)) (flatLaw (s+t)) := by
  have hp := (flat_preserving s).prod (MeasurePreserving.id (clocks t))
  refine ⟨measurable_advance,?_⟩
  rw [← hp.map_eq,Measure.map_map measurable_advance hp.measurable]
  apply MeasurePreserving.map_eq
  apply ((flat_preserving (s+t)).comp (join_clocks s t)).congr (measurable_advance.comp hp.measurable)
  filter_upwards [regular_pair s t] with p h
  exact slopes_join h.1 h.2.1 h.2.2

theorem flat_growth_integrable (s t : ℝ≥0) (i : ℤ) :
    Integrable (fun p => rise i p.1 p.2) ((flatLaw s).prod (clocks t)) :=
  (((flat_preserving s).prod (MeasurePreserving.id (clocks t))).integrable_comp
    (measurable_rise i).aestronglyMeasurable).mp (flat_rise_integrable s t i)

theorem flat_growth (s t : ℝ≥0) (i : ℤ) :
    (∫ p, rise i p.1 p.2 ∂(flatLaw s).prod (clocks t)) = mean (s+t) - mean s :=
  (integral_preserving ((flat_preserving s).prod (MeasurePreserving.id (clocks t)))
    (measurable_rise i)).symm.trans (flat_rise_mean s t i)

end
end KPZ.Equilibrium
