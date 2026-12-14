module

public import KPZ.Equilibrium.Flow

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def slopes (ω : Slice) : Profile := gradient (flow 0 ω)

def advance (y : Profile) (ω : Slice) : Profile := gradient (flow (pin y) ω)

def rise (i : ℤ) (y : Profile) (ω : Slice) : ℝ := ((flow (pin y) ω i - pin y i : ℤ) : ℝ)

@[fun_prop] theorem measurable_slopes : Measurable slopes :=
  continuous_gradient.measurable.comp (measurable_flow.comp (measurable_const.prodMk measurable_id))

@[fun_prop] theorem measurable_advance : Measurable (fun p : Profile × Slice => advance p.1 p.2) :=
  continuous_gradient.measurable.comp
    (measurable_flow.comp ((continuous_pin.measurable.comp measurable_fst).prodMk measurable_snd))

@[fun_prop] theorem measurable_rise (i : ℤ) :
    Measurable (fun p : Profile × Slice => rise i p.1 p.2) := by
  have hm : Measurable (fun p : Profile × Slice => flow (pin p.1) p.2) :=
    measurable_flow.comp ((continuous_pin.measurable.comp measurable_fst).prodMk measurable_snd)
  exact (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
    (((measurable_pi_apply _).comp hm).sub ((measurable_pi_apply _).comp
      (continuous_pin.measurable.comp measurable_fst)))

variable {ω η : Slice}

theorem continuous_advance (hω : Regular ω) : Continuous fun y => advance y ω :=
  continuous_gradient.comp ((continuous_flow hω).comp continuous_pin)

theorem continuous_rise (hω : Regular ω) (i : ℤ) : Continuous fun y => rise i y ω := by
  exact (continuous_of_discreteTopology (f := (Int.cast : ℤ → ℝ))).comp
    (((continuous_apply _).comp ((continuous_flow hω).comp continuous_pin)).sub
      ((continuous_apply _).comp continuous_pin))

theorem rise_nonneg (hω : Regular ω) (i : ℤ) (y : Profile) : 0 ≤ rise i y ω :=
  Int.cast_nonneg (sub_nonneg.mpr (flow_nondec hω _ i))

theorem advance_gradient (hω : Regular ω) (f : Profile) :
    advance (gradient f) ω = gradient (flow f ω) := by
  rw [advance,pin_gradient]
  simp only [sub_eq_add_neg,flow_const hω]
  funext i
  simp only [gradient]
  omega

theorem rise_gradient (hω : Regular ω) (i : ℤ) (f : Profile) :
    rise i (gradient f) ω = (flow f ω i : ℝ) - f i := by
  rw [rise,pin_gradient]
  simp only [sub_eq_add_neg,flow_const hω]
  push_cast
  ring

theorem rise_join (hω : Regular ω) (hη : Regular η) (hj : Regular (join (ω,η)))
    (i : ℤ) (y : Profile) :
    rise i y (join (ω,η)) = rise i y ω + rise i (advance y ω) η := by
  rw [advance,rise_gradient hη,rise,rise,flow_join hω hη hj]
  push_cast
  ring

theorem advance_join (hω : Regular ω) (hη : Regular η) (hj : Regular (join (ω,η)))
    (y : Profile) :
    advance y (join (ω,η)) = advance (advance y ω) η := by
  rw [advance,flow_join hω hη hj]
  exact (advance_gradient hη _).symm

theorem slopes_join (hω : Regular ω) (hη : Regular η) (hj : Regular (join (ω,η))) :
    slopes (join (ω,η)) = advance (slopes ω) η := by
  rw [slopes,slopes,advance_gradient hη,flow_join hω hη hj]

theorem regular_pair (s t : ℝ≥0) :
    ∀ᵐ p ∂(clocks s).prod (clocks t), Regular p.1 ∧ Regular p.2 ∧ Regular (join p) :=
  (Measure.quasiMeasurePreserving_fst.ae (regular_ae s)).and
    ((Measure.quasiMeasurePreserving_snd.ae (regular_ae t)).and
      ((join_clocks s t).quasiMeasurePreserving.ae (regular_ae (s+t))))

theorem evolve_flat (r : History) (i : ℤ) :
    evolve 1 (0 : Profile) r i = (evolve (α := ℕ) 1 (fun _ => 0) r i : ℤ) := by
  obtain ⟨w,p,e⟩ := height_attained 1 (0 : Profile) r.reverse i
  obtain ⟨v,q,g⟩ := height_attained 1 (fun _ => (0 : ℕ)) r.reverse i
  have hu := p.le_height 1 (fun _ => (0 : ℕ))
  have hl := q.le_height 1 (0 : Profile)
  simp only [List.reverse_reverse,Pi.zero_apply,zero_add,nsmul_one,Nat.cast_id] at e g hu hl
  omega

theorem flow_flat (t : ℝ≥0) :
    ∀ᵐ ω ∂clocks t, ∀ i, flow 0 ω i = (height i ω : ℤ) := by
  filter_upwards [regular_ae t,height_stabilizes t] with ω hw hs
  intro i
  obtain ⟨n,hn⟩ := hs i
  obtain ⟨B,hB,he⟩ := ((eventually_ge_atTop (window i n)).and (stabilizes hw i)).exists
  rw [← he,← hn B hB]
  exact evolve_flat _ _

theorem flow_zero_integrable (t : ℝ≥0) (i : ℤ) :
    Integrable (fun ω => (flow 0 ω i : ℝ)) (clocks t) := by
  have h : Integrable (fun ω => (height i ω : ℝ)) (clocks t) := by
    simpa using height_pow_integrable t i 1
  apply h.congr
  filter_upwards [flow_flat t] with ω he
  simp [he]

theorem flow_zero_mean (t : ℝ≥0) (i : ℤ) :
    (∫ ω, (flow 0 ω i : ℝ) ∂clocks t) = mean t := by
  rw [← mean_height t i]
  apply integral_congr_ae
  filter_upwards [flow_flat t] with ω he
  simp [he]

theorem flat_rise (s t : ℝ≥0) (i : ℤ) :
    ∀ᵐ p ∂(clocks s).prod (clocks t),
      rise i (slopes p.1) p.2 = (flow 0 (join p) i : ℝ) - flow 0 p.1 i := by
  filter_upwards [regular_pair s t] with p h
  rw [slopes,rise_gradient h.2.1,← flow_join h.1 h.2.1 h.2.2]

theorem flat_rise_integrable (s t : ℝ≥0) (i : ℤ) :
    Integrable (fun p => rise i (slopes p.1) p.2) ((clocks s).prod (clocks t)) := by
  have h1 := (join_clocks s t).integrable_comp_of_integrable (flow_zero_integrable (s+t) i)
  have h2 := (flow_zero_integrable s i).comp_fst (ν := clocks t)
  apply (h1.sub h2).congr
  filter_upwards [flat_rise s t i] with p h
  exact h.symm

theorem flat_rise_mean (s t : ℝ≥0) (i : ℤ) :
    (∫ p, rise i (slopes p.1) p.2 ∂(clocks s).prod (clocks t)) = mean (s+t) - mean s := by
  have h1 := (join_clocks s t).integrable_comp_of_integrable (flow_zero_integrable (s+t) i)
  have h2 := (flow_zero_integrable s i).comp_fst (ν := clocks t)
  change Integrable (fun p => (flow 0 (join p) i : ℝ)) _ at h1
  rw [integral_congr_ae (flat_rise s t i),integral_sub h1 h2]
  congr 1
  · have h : Measurable (fun ω => (flow 0 ω i : ℝ)) :=
      (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp ((measurable_pi_apply _).comp
        (measurable_flow.comp (measurable_const.prodMk measurable_id)))
    exact (integral_preserving (join_clocks s t) h).trans (flow_zero_mean (s+t) i)
  · rw [integral_fun_fst (fun ω => (flow 0 ω i : ℝ)),probReal_univ,one_smul,flow_zero_mean]

end
end KPZ.Equilibrium
