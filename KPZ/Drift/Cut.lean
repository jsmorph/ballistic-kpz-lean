module

public import KPZ.Drift.Cubic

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

theorem zero_mean (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) :
    (∫ w, gain τ 0 0 w ∂(σ.prod ν : Measure Pair)) = 0 := by
  apply Eq.trans _ (zero_current hρ hl τ).2
  apply integral_congr_ae
  have hp : ∀ᵐ w ∂(σ.prod ν : Measure Pair), w.1 0 = 0 := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (pinned hρ hl)
  filter_upwards [hp] with w hw
  simp [gain,addDrift,hw]

theorem linear_zero (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hj : LinearCurrent σ ν j) : j 0 = 0 := by
  have h := hj unitTime 0
  rw [linearDrift_zero,zero_mean hρ hl,show unitTime.val = 1 from rfl,one_mul] at h
  exact h.symm

def Limits (τ : Time) (A : ℝ≥0) (r : ℝ) (w : Pair) :=
  ∀ g : Line, LipschitzWith A g → ∀ x, offer τ (addDrift g w) 0 0 ≤
    offer τ (addDrift g w) 0 x → |x-0| ≤ r

theorem Limits.compare (hr : Limits τ A r w)
    (hs : Stable τ w) (hg : LipschitzWith A g) (hf : LipschitzWith A f)
    (hg₀ : g 0 = 0) (hf₀ : f 0 = 0)
    (h : ∀ x : ℝ, |x| ≤ r → g x ≤ f x + a) :
    gain τ g 0 w ≤ gain τ f 0 w + a := by
  obtain ⟨x,hx⟩ := (hs g hg).maximizes 0 |>.1
  have he := (hs f hf).maximizes 0 |>.2 (mem_range_self x)
  have hi := hr g hg x (((hs g hg).maximizes 0).2 (mem_range_self 0) |>.trans_eq hx.symm)
  rw [sub_zero] at hi
  rw [gain,gain,hg₀,hf₀,← hx]
  simp only [offer,addDrift,ContinuousMap.add_apply] at he ⊢
  linarith only [h x hi,he]

theorem Limits.error (hr : Limits τ A r w) (hr' : 0 ≤ r)
    (hs : Stable τ w) (hp : |p| ≤ A) (hb : 0 < b) :
    |gain τ (clip b p) 0 w - gain τ (linearDrift p) 0 w| ≤
      2*|p| * r^4/b^3 := by
  have hv (x : ℝ) (hx : |x| ≤ r) :
      |clip b p x - linearDrift p x| ≤ 2*|p| * r^4/b^3 := by
    rw [linearDrift_apply]
    rcases le_total |x| b with h|h
    · rw [clip_inside h,sub_self,abs_zero]
      positivity
    have h₁ := (clip_lipschitz b (A := ‖p‖₊) (p := p) (by simp)).dist_le_mul x 0
    rw [clip_at_zero,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,coe_nnNorm,Real.norm_eq_abs] at h₁
    rw [le_div_iff₀ (by positivity : 0 < b^3)]
    have h₂ := abs_sub (clip b p x) (p*x)
    rw [abs_mul] at h₂
    apply le_trans (mul_le_mul (h₂.trans (add_le_add h₁ le_rfl))
      (pow_le_pow_left₀ hb.le (h.trans hx) 3) (by positivity) (by positivity))
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (abs_nonneg p))
      (show 0 ≤ r^3 by positivity)
    linarith only [h₃]
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (hr.compare hs (clip_lipschitz b hp)
    (linearDrift_lipschitz hp) (by simp) (by simp)
    fun x hx => sub_le_iff_le_add'.mp (abs_le.mp (hv x hx)).2),
    sub_le_iff_le_add'.mpr (hr.compare hs (linearDrift_lipschitz hp)
      (clip_lipschitz b hp) (by simp) (by simp)
      fun x hx => sub_le_iff_le_add'.mp ((abs_sub_le_iff.mp (hv x hx)).2))⟩

def cutMean (σ : LineLaw) (ν : FieldLaw) (τ : Time) (b p : ℝ) :=
  ∫ w, gain τ (clip b p) 0 w ∂(σ.prod ν : Measure Pair)

theorem cut_error (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hj : LinearCurrent σ ν j) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : Time, τ.val ≤ 1 → ∀ b : ℝ, 0 < b →
      |cutMean σ ν τ b p - τ.val*j p| ≤ C*(W₀ τ)^4/b^3 := by
  obtain ⟨D,hD,h⟩ := norms hρ hl ‖p‖₊ 1 (q := 4) (by norm_num) (by norm_num)
  refine ⟨2*|p| * D^4,by positivity,fun τ ht b hb => ?_⟩
  obtain ⟨R,_,hr,hR,he,_⟩ := h τ ht 0
  have hh := hR.sq.square_integral
  simp only [Pi.pow_apply,← pow_mul] at hh
  norm_num at hh
  have hi := (clip_memLp hρ hl τ b p).integrable (by norm_num)
  have hi' := (linear_memLp hρ hl τ p).integrable (by norm_num)
  rw [cutMean,← hj,← integral_sub hi hi']
  apply abs_integral_le_integral_abs.trans
  have hf : Integrable (fun w => 2*|p| * R w^4/b^3) (σ.prod ν : Measure Pair) :=
    (hh.1.const_mul _).div_const _
  apply le_trans (integral_mono_ae ((hi.sub hi').abs) hf ?_)
  · rw [integral_div,integral_const_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc (2*|p|)]
    exact mul_le_mul_of_nonneg_left (hh.2.trans_eq (by rw [mul_pow])) (by positivity)
  filter_upwards [he,stable hρ hl τ] with w hw hs
  exact Limits.error hw (hr w) hs (p := p) (by simp) hb

end Parabola

end
end KPZ.Drift
