module

public import KPZ.RoadUpper.Transfer

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Real Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

variable {Λ m : ℕ}

open Penalty in
theorem fine_law (hΛ : 0 < Λ) (n : ℕ) :
    MeasurePreserving collapse (grid (tau Λ) (n*Λ^10)) (clocks n) := by
  have h := collapse_grid (tau Λ) (n*Λ^10)
  rw [tau,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one] at h
  exact h

def bad (R : ℕ) (x : ℤ) (m : ℕ) : Set (Sample m) :=
  (fun ω => slices ω (window 0 R)) ⁻¹' {rs | ¬∀ r ∈ rs, r.length ≤ 1} ∪
    collapse ⁻¹' {ω | passageScore 0 x ω = ⊥}

theorem bad_measurable (Λ n R : ℕ) (x : ℤ) : MeasurableSet (bad R x n) :=
  (MeasurableSet.of_discrete.preimage (grid_slices (Penalty.tau Λ) n _).measurable).union
    ((measurable_unreachable 0 x).preimage (collapse_grid (Penalty.tau Λ) n).measurable)

def error (Λ n R : ℕ) (q : ℝ) :=
  n*(2*R+1:ℝ)^2/(Λ:ℝ)^10 + exp (-reachRate q*n)

theorem bad_prob (hΛ : 0 < Λ) (hn : 0 < n) (R : ℕ)
    (hq : q < 1) (hx : |(x:ℝ)| ≤ q*n) :
    (grid (Penalty.tau Λ) (n*Λ^10)).real (bad R x (n*Λ^10)) ≤ error Λ n R q := by
  unfold bad error
  apply (measureReal_union_le _ _).trans
  rw [(grid_slices (Penalty.tau Λ) _ _).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet,
    (fine_law hΛ n).measureReal_preimage (measurable_unreachable 0 x).nullMeasurableSet]
  apply add_le_add
  · apply (Witness.multiple_bound _ _ _).trans
    rw [Penalty.tau,NNReal.coe_inv,NNReal.coe_pow,NNReal.coe_natCast,Nat.cast_mul,
      Nat.cast_pow,window_card]
    push_cast
    exact le_of_eq (by field_simp)
  simpa using inaccessible_le (i := 0) (j := x) (t := n) (by positivity) hq (by simpa using hx)

theorem bridge_under_error (hΛ : 0 < Λ) (hx : x.natAbs ≤ R) (hx' : x.natAbs ≤ n)
    {ω : Sample (n*Λ^10)} (hc : Coherent ω) :
    speed*n - Road.bridgeGain Λ (Penalty.layers ω) (R+1) x ≤
      residue n x (collapse ω (window 0 R)) +
      (bad R x (n*Λ^10)).indicator (fun _ => (speed+Λ)*n) ω := by
  by_cases hb : ω ∈ bad R x (n*Λ^10)
  · rw [Set.indicator_of_mem hb]
    have h := Road.bridge_lower Λ (Penalty.layers ω)
      (hx'.trans (Nat.le_mul_of_pos_right n (by positivity))) (Nat.le_succ_of_le hx)
    have h' : 0 ≤ residue n x (collapse ω (window 0 R)) := capped_nonneg _ _
    linarith only [h,h',mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr hx') (Nat.cast_nonneg (α := ℝ) Λ)]
  rw [Set.indicator_of_notMem hb,add_zero]
  exact bridge_good Λ n hc (Classical.byContradiction fun hh => hb (.inl hh)) hx (fun hh => hb (.inr hh))


theorem bridge_cost (hΛ : 0 < Λ) (hn : 0 < n) (hx : x.natAbs ≤ R)
    (hq : q < 1) (hx' : |(x:ℝ)| ≤ q*n) :
    speed*n - Road.bridgeMean Λ (n*Λ^10) (R+1) x ≤
      (∫ ω, stripCost (window 0 R) {0} {x} ω ∂grid 1 n) +
      error Λ n R q * ((speed+Λ)*n) := by
  have hn' : x.natAbs ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simpa using hx'.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hq.le)
  have hm := Penalty.bits_law Λ (n*Λ^10)
  have hu := (clocks_in n (window 0 R)).comp (fine_law hΛ n)
  have hi := hm.integrable_comp_of_integrable (Road.integrable_bridge Λ
    (hn'.trans (Nat.le_mul_of_pos_right n (by positivity))) (Nat.le_succ_of_le hx))
  have hr := hu.integrable_comp_of_integrable (residue_integrable n x (window 0 R))
  have hh := bad_measurable Λ (n*Λ^10) R x
  have hc := (integrable_const (μ := grid (Penalty.tau Λ) (n*Λ^10))
    ((speed+(Λ:ℝ))*n)).indicator hh
  have h := integral_mono_ae ((integrable_const (speed*(n:ℝ))).sub hi) (hr.add hc)
    ((grid_consistent (Penalty.tau Λ) (n*Λ^10)).mono (fun _ h =>
      bridge_under_error hΛ hx hn' h))
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_sub (integrable_const (speed*(n:ℝ))) hi, integral_const, probReal_univ, one_smul,
    integral_add hr hc,integral_indicator hh,setIntegral_const,smul_eq_mul] at h
  rw [Road.bridgeMean,← integral_preserving hm (Road.measurable_bridge Λ _ (R+1) x)]
  have hs := speed_pos
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right (bad_prob hΛ hn R hq hx')
    (by positivity)))
  exact (integral_preserving hu (Measurable.of_discrete (f := residue n x))).le.trans
    (residue_mean n x (window 0 R))

end
end KPZ.RoadUpper
