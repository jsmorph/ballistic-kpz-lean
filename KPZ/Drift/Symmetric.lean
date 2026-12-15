module

public import KPZ.Drift.Rescale

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
variable {j : ℝ → ℝ} {n m : ℕ}

namespace Parabola

theorem tilted_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hj : LinearCurrent σ ν j) (V : ℝ≥0) (hw : ∀ n, W₀ (step n) ≤ K/index n^8)
    (hs : ∀ n, size W₀ n ≤ K/index n^6) (p : ℝ) :
    Tendsto (fun n => (index n)^12 * tiltedPair σ ν V (step n) (size W₀ n) p)
      atTop (𝓝 (j p+j (-p))) := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp
    (((vanishing hl hs).const_mul (p^2)).div_const V)
  rw [mul_zero,zero_div,exp_zero] at he
  have ht := he.mul ((cut_limit hρ hl hj hw p).add (cut_limit hρ hl hj hw (-p)))
  rw [one_mul] at ht
  exact ht.congr (fun n => by simp only [Function.comp_apply,tiltedPair];ring)

def curvature (σ : LineLaw) (ν : FieldLaw) (V : ℝ≥0) (W₀ : Curve) (n : ℕ) :=
  (index n)^12 * ((parameter V (size W₀ n) 1)^2 * coeff σ ν (step n) (size W₀ n))

theorem curvature_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (hj : LinearCurrent σ ν j) (hp : 0 ≤ p) :
    Tendsto (fun n => p^2*curvature σ ν V W₀ n) atTop (𝓝 (j p+j (-p))) := by
  obtain ⟨K,hK,hk⟩ := scales hρ hl h hV hj
  obtain ⟨C,hC,hc⟩ := tilt_bound hρ hl h hV
  let M := p*K/V
  let X (n : ℕ) := (index n)^12 * tiltedPair σ ν V (step n) (size W₀ n) p
  have hm : Tendsto (fun n => M/(index n)^3) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp index_limit).const_div_atTop _
  have ht : Tendsto X atTop (𝓝 (j p+j (-p))) :=
    tilted_limit hρ hl hj V (fun n => (hk n).2.1) (fun n => (hk n).2.2.1) p
  have hd : Tendsto (fun n => X n-p^2*curvature σ ν V W₀ n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
      (index_limit.const_div_atTop (C*K*M^3))
    filter_upwards [hm.eventually_le_const zero_lt_one] with n hn
    have h₁ := zero_lt_one.trans_le hK
    have hi := index_pos n
    have hv := NNReal.coe_pos.mpr hV
    have hs := size_pos hl n
    have hp' : 0 ≤ parameter V (size W₀ n) p := by unfold parameter;positivity
    have hx : parameter V (size W₀ n) p ≤ M/index n^3 := by
      apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hk n).2.2.2 hp) hv.le)
      exact le_of_eq (by unfold M;ring)
    have hh := hc (step n) (step_le n) _ hs p hp' (hx.trans hn)
    have hr := mul_le_mul (mul_le_mul_of_nonneg_left (hk n).1 hC)
      (pow_le_pow_left₀ hp' hx 3) (pow_nonneg hp' _) (by positivity)
    have h₀ := mul_le_mul_of_nonneg_left (hh.trans hr) (pow_nonneg hi.le 12)
    rw [Real.dist_eq,sub_zero]
    have he : X n-p^2*curvature σ ν V W₀ n =
        (index n)^12*(tiltedPair σ ν V (step n) (size W₀ n) p -
          (parameter V (size W₀ n) p)^2*coeff σ ν (step n) (size W₀ n)) := by
      simp only [X,curvature,parameter]
      ring
    rw [he,abs_mul,abs_of_pos (pow_pos hi 12)]
    exact h₀.trans_eq (by field_simp)
  have he := ht.sub hd
  rw [sub_zero] at he
  exact he.congr (fun n => sub_sub_cancel _ _)

theorem symmetric (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) (hj : LinearCurrent σ ν j) (p : ℝ) :
    j p+j (-p) = p^2*(j 1+j (-1)) := by
  have h₁ := curvature_limit hρ hl h hV hj zero_le_one
  simp only [one_pow,one_mul] at h₁
  have he := tendsto_nhds_unique (curvature_limit hρ hl h hV hj (abs_nonneg p))
    (h₁.const_mul (|p|^2))
  rw [sq_abs] at he
  rcases le_total 0 p with hp|hp
  · rwa [abs_of_nonneg hp] at he
  rwa [abs_of_nonpos hp,neg_neg,add_comm] at he

end Parabola

end
end KPZ.Drift
