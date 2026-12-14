module

public import KPZ.Fields.CutGap
public import KPZ.Fields.FirstMoment
public import KPZ.Intervals.Covariance
public import KPZ.Intervals.Optimizers

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals Real

variable {ρ : ProbabilityMeasure Profile} {t : ℝ≥0} {a b R : ℝ}
  {x y : ℤ} {ξ : Trajectory}

def sample (a b : ℝ) (ξ : Trajectory) : Slice := reverse (noise ξ (a,b))

theorem sample_law (hπ : StationarySlopes ρ) (hab : b-a = (t : ℝ)) :
    MeasurePreserving (sample a b) (joint hπ) (clocks t) := by
  have h := (reverse_clocks _).comp (noise_clocks hπ a b)
  rw [show duration a b = t by simp [duration,hab]] at h
  exact h

theorem maximizing_cost (h : Maximizes a b y x ξ) (hab : b-a = (t : ℝ)) :
    passageScore x y (sample a b ξ) ≠ ⊥ ∧
    Q0 t x y (sample a b ξ) = H a y ξ - H b x ξ := by
  obtain ⟨k,hk,h⟩ := h
  change passageScore x y (sample a b ξ) = ↑k at hk
  rw [hab] at h
  exact ⟨by simp [hk],by rw [Q0,score0_eq hk]; linarith⟩

theorem offer_cost (hπ : StationarySlopes ρ) (hab : b-a = (t : ℝ)) :
    ∀ᵐ ξ ∂joint hπ, ∀ x y : ℤ, passageScore x y (sample a b ξ) ≠ ⊥ →
      H a y ξ - H b x ξ ≤ Q0 t x y (sample a b ξ) := by
  have ha := sub_nonneg.mp (hab.ge.trans' t.coe_nonneg)
  filter_upwards [H_offer hπ ha] with ξ h x y hy
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hy
  have hh := h y x k hk.symm
  rw [hab] at hh
  rw [Q0,score0_eq hk.symm]
  linarith

def escape (t : ℝ≥0) (x : ℤ) (R : ℝ) : Set Trajectory :=
  {ξ | ∃ y, Maximizes (-t) 0 y x ξ ∧ R < radius t (y-x)}

theorem escape_measurable (t : ℝ≥0) (x : ℤ) (R : ℝ) :
    MeasurableSet (escape t x R) := by
  simp only [escape,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun _ => (Maximizes.measurable _ _ _ _).inter
    (MeasurableSet.const _)

theorem escape_mono (t : ℝ≥0) (x : ℤ) {R S : ℝ} (h : R ≤ S) :
    escape t x S ⊆ escape t x R := by
  rintro ξ ⟨y,hy,hz⟩
  exact ⟨y,hy,h.trans_lt hz⟩

theorem escape_shift (hπ : StationarySlopes ρ) (t : ℝ≥0) (x : ℤ) (R : ℝ) :
    (joint hπ).real (escape t x R) ≤ (joint hπ).real (escape t 0 R) := by
  have h := moveSpace_law (translation x) hπ
  rw [← h.measureReal_preimage (escape_measurable t 0 R).nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [maximizing_moveSpace (translation x) hπ (-t) 0] with ξ hξ
  rintro ⟨y,hy,hz⟩
  refine ⟨y-x,(hξ _ _).mpr ?_,by simpa using hz⟩
  change Maximizes (-t) 0 (y-x+x) (0+x) ξ
  simpa using hy

theorem escape_radius (h : ξ ∉ escape t x R) (ht : 0 < t) (hy : Maximizes (-t) 0 y x ξ) :
    |(y : ℝ)-x| ≤ R * (maxSpeed*spatialWidth t) := by
  rw [← Int.cast_sub,← div_le_iff₀ (mul_pos maxSpeed_pos (spatialWidth_pos ht))]
  exact le_of_not_gt fun hz => h ⟨y,hy,hz⟩

theorem escape_coarse (hπ : StationarySlopes ρ) (ht : 0 < t) {u : ℝ}
    (h : maxSpeed*t + u ≤ R * (maxSpeed*spatialWidth t)) :
    (joint hπ).real (escape t x R) ≤ exp (-u) := by
  let n := ⌈maxSpeed*t + u⌉₊
  apply le_trans _ ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((maximizing_tail hπ (-t) 0 x n).trans (min_le_right _ _))).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    rintro ξ ⟨y,hy,hz⟩
    refine ⟨y,?_,hy⟩
    apply Nat.ceil_le.mpr
    rw [cast_abs_int]
    exact h.trans ((lt_div_iff₀ (mul_pos maxSpeed_pos (spatialWidth_pos ht))).mp hz).le
  · rw [ENNReal.toReal_ofReal (exp_pos _).le,exp_le_exp,
      show duration (-(t:ℝ)) 0 = t by simp [duration]]
    have he : maxSpeed*t+u ≤ n := Nat.le_ceil _
    unfold maxSpeed at he
    linarith [t.coe_nonneg]

end
end KPZ.Fields
