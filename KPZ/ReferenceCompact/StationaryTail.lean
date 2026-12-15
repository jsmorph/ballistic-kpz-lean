module

public import KPZ.ReferenceCompact.Row

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}

theorem cost_estimate (hx : Inner D u x) (hD : 1 ≤ D) (hu : 1 ≤ u)
    (hm : (m:ℝ) ≤ D^3) (hj : |(j:ℝ)-m/2| ≤ D^2) :
    tangent m j x ≤ 768*u^2*D := by
  have hd : 0 < D := by linarith
  have h₀ : 0 < x := by linarith [hx.1.1]
  have h₁ : 0 < 1-x := by linarith [hx.1.2]
  have he : tangent m j x =
      (2*m*(x-1/2)^2 + 2*(j-m/2)*(x-1/2))/(x*(1-x)) := by
    unfold tangent
    field_simp
    ring
  have hq : (x-1/2)^2 ≤ (2*u/D)^2 := by rw [← sq_abs];gcongr;exact hx.2
  have ht : (j-m/2)*(x-1/2) ≤ D^2*(2*u/D) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul hj hx.2 (abs_nonneg _) (sq_nonneg _)
  rw [he,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*(D^3*(2*u/D)^2)+2*(D^2*(2*u/D)) := by
      linarith only [mul_le_mul hm hq (sq_nonneg _) (by positivity),ht]
    _ ≤ 12*u^2*D := by
      have hh : u ≤ u^2 := by nlinarith
      rw [show D^3*(2*u/D)^2 = 4*u^2*D by field_simp;ring,
        show D^2*(2*u/D) = 2*u*D by field_simp]
      linarith only [mul_le_mul_of_nonneg_right hh hd.le]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hx.denominator
        (show 0 ≤ 768*u^2*D by positivity)]

theorem stationary_upper (hb : Near D u β) (hD : 1 ≤ D) (hu : 1 ≤ u)
    (hm : (m:ℝ) ≤ D^3) (hj : |(j:ℝ)-m/2| ≤ D^2) (hj' : m = 0 ∨ 0 ≤ j) :
    Except (process β) (2*exp (-u)) (fun w => Reference.height m w j ≤ 776*u^2*D) := by
  have hd : 0 < D := by linarith
  have hh : u ≤ u^2 := by nlinarith
  rcases hj' with he|hj'
  · subst m
    have hs := row_upper hb hD hu (k := j) (by simpa using hj)
    refine (hs.mono (by linarith [exp_pos (-u)] : exp (-u) ≤ 2*exp (-u))).imp
      fun _ hv => hv.trans ?_
    gcongr
    linarith
  obtain ⟨α,γ,ha,hc,h₁,h₂,h₃⟩ := hb.bracket hD hu
  have ht := height_bound hj' (by positivity) (by positivity) ha hc
    (cost_estimate h₁ hD hu hm hj) (cost_estimate h₂ hD hu hm hj)
    (cost_estimate h₃ hD hu hm hj)
  rw [show -u = 1/(8*D)*(768*u^2*D) - (96*u^2+u) by field_simp;ring]
  apply exp_test (by unfold Reference.height;fun_prop) ht (by norm_num)
  intro w hw
  field_simp
  linarith only [lt_of_not_ge hw,mul_le_mul_of_nonneg_right hh hd.le]

end
end KPZ.ReferenceCompact
