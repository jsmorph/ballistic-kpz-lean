module

public import KPZ.Mixing.Earlier

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Complex

def defect (z θ x y : ℝ) : ℂ :=
  phase (z+θ*(x+y)) - phase (z+θ*x) - I*θ*(phase (z+θ*x)*y) +
    ((θ:ℂ)^2/2) * (phase z * ↑(y^2))

theorem defect_bound (z θ x y : ℝ) :
    ‖defect z θ x y‖ ≤ |θ|^3 * ((4*|y|+|x|)*|y|^2) := by
  have he : defect z θ x y =
      phase (z+θ*x)*(phase (θ*y)-1-I*↑(θ*y)+((↑(θ*y):ℂ)^2/2)) +
      ((θ:ℂ)^2/2) * (phase z*(1-phase (θ*x)) * ↑(y^2)) := by
    unfold defect
    rw [mul_add,← add_assoc,phase_add (z+θ*x),phase_add z]
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_phase,one_mul,norm_mul,norm_div,norm_pow,norm_real,
    Real.norm_eq_abs,norm_ofNat,norm_mul,norm_mul,norm_phase,one_mul,norm_sub_rev,
    norm_real,Real.norm_eq_abs,abs_pow]
  apply (add_le_add (phase_third _)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (phase_first _) (sq_nonneg _))
      (by positivity))).trans
  rw [abs_mul,abs_mul]
  exact le_of_eq (by ring)

variable {σ : LineLaw} {φ : Line → ℝ} {C a u t T : ℝ}

private theorem defect_integral (h : RegularLaw σ) (hm : MeanTest σ) (hφ : Earlier a φ)
    (hau : a ≤ u) (ht : 0 < t) (θ : ℝ) :
    (∫ f, defect (φ f) θ (gap a u f) (gap u (u+t) f) ∂(σ : Measure Line)) =
      characteristic σ (extend φ θ a (u+t)) - characteristic σ (extend φ θ a u) +
      ((θ:ℂ)^2/2) * weighted σ φ (square t u) := by
  have hl := hφ.extend θ hau
  have hr := hφ.extend θ (show a ≤ u+t by linarith)
  have h₀ := (h.mem_gap u (u+t)).integrable (by norm_num)
  have h₁ : Integrable (square t u) (σ : Measure Line) := h.gap_sq _ _
  have hi := (phase_integrable (μ := (σ : Measure Line)) hr.measurable).sub'
    (phase_integrable hl.measurable)
  have hj := (phase_integrable_mul hl.measurable h₀).const_mul (I*θ)
  have hk := (phase_integrable_mul hφ.measurable h₁).const_mul ((θ:ℂ)^2/2)
  have he (f : Line) : gap a u f + gap u (u+t) f = gap a (u+t) f := by
    unfold gap; ring
  unfold defect
  simp_rw [he]
  change (∫ f, phase (extend φ θ a (u+t) f) - phase (extend φ θ a u f) -
    I*θ*(phase (extend φ θ a u f)*↑(gap u (u+t) f)) +
    ((θ:ℂ)^2/2)*(phase (φ f)*↑(square t u f)) ∂(σ : Measure Line)) = _
  rw [integral_add (hi.sub' hj) hk,integral_sub hi hj,
    integral_sub (phase_integrable hr.measurable) (phase_integrable hl.measurable),
    integral_const_mul,integral_const_mul]
  have hh := hl.cancel hm (show u < u+t by linarith)
  unfold weighted at hh
  rw [hh,mul_zero,sub_zero]
  rfl


def MomentBound (σ : LineLaw) (C : ℝ) :=
  ∀ a b : ℝ, a ≤ b →
    Response.NormBound (σ : Measure Line) (gap a b) 8 (C * Real.sqrt (b-a))

private theorem moment (hc : MomentBound σ C) (hC : 0 < C) (hau : a ≤ u)
    (ht : 0 < t) (hT : t ≤ T) (hu : u-a ≤ T) :
    Response.NormBound (σ : Measure Line)
      (fun f => (4*|gap u (u+t) f|+|gap a u f|)*|gap u (u+t) f|^2)
      1 (5*C^3*Real.sqrt T*t) := by
  have hx := (hc a u hau).down (by norm_num : (2:ℝ≥0∞) ≤ 8)
  have hy := hc u (u+t) (by linarith)
  rw [add_sub_cancel_left] at hy
  have h₁ := hx.abs.mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) hC.le)
  have h₂ := (hy.down (by norm_num : (2:ℝ≥0∞) ≤ 8)).abs.mono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT) hC.le)
  have h₃ := ((hy.down (by norm_num : (4:ℝ≥0∞) ≤ 8)).abs).sq
  rw [mul_pow,Real.sq_sqrt ht.le] at h₃
  have hu' := (h₂.const_mul (by norm_num : (0:ℝ) ≤ 4)).add h₁ (by norm_num)
  exact (hu'.mul h₃ (r := 1)).mono (by exact le_of_eq (by ring))

theorem step (h : RegularLaw σ) (hm : MeanTest σ) (hφ : Earlier a φ)
    (hc : MomentBound σ C) (hC : 0 < C) (hau : a ≤ u)
    (ht : 0 < t) (hT : t ≤ T) (hu : u-a ≤ T) (θ : ℝ) :
    ‖characteristic σ (extend φ θ a (u+t)) - characteristic σ (extend φ θ a u) +
      ((θ:ℂ)^2/2) * weighted σ φ (square t u)‖ ≤ 5*|θ|^3*C^3*Real.sqrt T*t := by
  have hh := (moment hc hC hau ht hT hu).const_mul (by positivity : 0 ≤ |θ|^3)
  rw [← defect_integral h hm hφ hau ht]
  apply (norm_integral_le_of_norm_le (hh.finite.integrable le_rfl)
    (ae_of_all _ fun _ => defect_bound _ _ _ _)).trans
  exact ((le_abs_self _).trans (hh.mean le_rfl)).trans_eq (by ring)

end
end KPZ.Mixing
