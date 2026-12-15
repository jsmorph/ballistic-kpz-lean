module

public import KPZ.RealMotion.Interval

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

def Reachable (q M : ℝ) (t : ℝ≥0) (ω : Slice) :=
  ∀ i ∈ rangeBox M t, ∀ o ∈ rangeBox M t, Outer q (1/2) t i o ω

theorem cones (hq : Cone q) (hM : 0 < M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ r : ℝ, r ≤ √(t:ℝ) →
      Except (clocks t) (B*exp (-r)) (Reachable q M t) := by
  obtain ⟨c,hc,ho⟩ := hq.outer Range.estimates.window (by norm_num : (0:ℝ) < 1/2)
  let B := max ((2*M+1)^2*(8/c^2)) (exp (2/c))
  have hb : exp (2/c) ≤ B := le_max_right _ _
  refine ⟨B,(one_le_exp (by positivity)).trans hb,?_⟩
  intro t ht r hr
  by_cases h : r ≤ c/2*t
  · exact (outer_union hc hM ho ht h).mono (mul_le_mul_of_nonneg_right
      (show (2*M+1)^2*(8/c^2) ≤ B from le_max_left _ _) (exp_pos _).le)
  have hp : 0 < √(t:ℝ) := sqrt_pos.mpr (NNReal.coe_pos.mpr (zero_lt_one.trans_le ht))
  have h₁ : r ≤ 2/c := by
    apply hr.trans
    rw [le_div_iff₀ hc]
    apply le_of_mul_le_mul_right _ hp
    linarith only [not_le.mp h,hr,congrArg (fun x => x*c) (mul_self_sqrt t.coe_nonneg)]
  apply measureReal_le_one.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
  rw [← exp_add]
  exact one_le_exp (by linarith)

def slope (q M : ℝ) := loss q/(2*(1+2*M))

theorem slope_pos (hq : Cone q) (hM : 0 < M) : 0 < slope q M :=
  div_pos (Range.estimates.window.loss_pos hq.pos hq.lt.le) (by positivity)

theorem far (h : Reachable q M t ω) (hq : Cone q) (hM : 0 < M) (ht : 0 < t)
    (hi : |(i:ℝ)| ≤ M*t) (ho : |(o:ℝ)| ≤ M*t) (hz : q*t < |(o:ℝ)-i|)
    (hg : passageScore i o ω ≠ ⊥) :
    slope q M*((t:ℝ)+|(o:ℝ)-i|) ≤ Q0 t i o ω := by
  have h₁ := (h i (range_mem hi) o (range_mem ho)).2 hz hg
  have h₂ := hq.far_cost ht hz.le
  have h₃ : (t:ℝ)+|(o:ℝ)-i| ≤ (1+2*M)*t := by
    linarith only [abs_sub (o:ℝ) i,hi,ho]
  refine (mul_le_mul_of_nonneg_left h₃ (slope_pos hq hM).le).trans ?_
  have h₄ : slope q M*((1+2*M)*t) = loss q*t/2 := by
    unfold slope
    field_simp
  linarith only [h₁,h₂,h₄]

end
end KPZ.RealMotion
