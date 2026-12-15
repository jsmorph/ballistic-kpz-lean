module

public import KPZ.Jump.Rare

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

def slope (a b c p q : ℝ) := Drift.segment a b p + Drift.segment b c q

theorem slope_lip (a b c : ℝ) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    LipschitzWith 2 (slope a b c p q) := by
  rw [show (2:ℝ≥0) = 1+1 by norm_num]
  exact (segment_lipschitz a b (A := 1) hp).add (segment_lipschitz b c hq)

def energy (a b c p q : ℝ) (f : Line) :=
  p/2 * Drift.gap a b f - p^2*(b-a)/4 + (q/2 * Drift.gap b c f - q^2*(c-b)/4)

@[fun_prop] theorem continuous_energy (a b c p q : ℝ) :
    Continuous (energy a b c p q) := by unfold energy;fun_prop

theorem shift (h : Brownian.Law σ 2) (hab : a < b) (hbc : b < c) (p q : ℝ) :
    TiltLaw.Shift σ (slope a b c p q) (energy a b c p q) := by
  have hh := (TiltLaw.Shift.interval h (by norm_num) hab p).add
    (TiltLaw.Shift.interval h (by norm_num) hbc q)
  have he (f : Line) :
      Drift.gap a b (f-Drift.segment b c q) = Drift.gap a b f := by
    simp only [Drift.gap,ContinuousMap.sub_apply,segment_left hbc.le hab.le]
    ring
  norm_num [he] at hh
  exact hh

theorem mass (h : Brownian.Law σ 2) (ν : FieldLaw)
    (hab : a < b) (hbc : b < c) (p q : ℝ) :
    (∫ f, exp (energy a b c p q f) ∂(σ : Measure Line)) = 1 := by
  have he := (shift h hab hbc p q).2 ν (measurable_const (a := (1:ℝ)))
  have hm : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  simpa only [mul_one,mean_map hm (continuous_energy a b c p q).measurable.exp,integral_const,
    probReal_univ,one_smul] using he.symm

theorem density_norm (h : Brownian.Law σ 2) (ν : FieldLaw)
    (hab : a < b) (hbc : b < c) (h₁ : b-a ≤ 1) (h₂ : c-b ≤ 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    NormBound (σ : Measure Line) (fun f => exp (energy a b c p q f)) 2 (exp 1) := by
  let K := p^2*(b-a)/2 + q^2*(c-b)/2
  have he (f : Line) :
      exp (energy a b c p q f)^2 = exp K * exp (energy a b c (2*p) (2*q) f) := by
    rw [← exp_nat_mul,← exp_add]
    congr 1
    unfold energy K
    push_cast
    ring
  apply norm_of_square (continuous_energy _ _ _ _ _).measurable.exp (exp_pos _).le
  · simp_rw [he]
    apply Integrable.const_mul
    by_contra hn
    have h₃ := mass h ν hab hbc (2*p) (2*q)
    rw [integral_undef hn] at h₃
    exact zero_ne_one h₃
  simp_rw [he]
  rw [integral_const_mul,mass h ν hab hbc,mul_one,← exp_nat_mul,exp_le_exp]
  have hp' : p^2 ≤ 1 := by simpa using sq_le_sq.mpr (hp.trans (le_abs_self _))
  have hq' : q^2 ≤ 1 := by simpa using sq_le_sq.mpr (hq.trans (le_abs_self _))
  unfold K
  push_cast
  nlinarith only [mul_le_mul hp' h₁ (sub_pos.mpr hab).le zero_le_one,
    mul_le_mul hq' h₂ (sub_pos.mpr hbc).le zero_le_one]

theorem invariant (h : Normalized σ ν) (τ : Time) :
    MeasurePreserving (Profiles.update τ) (σ.prod ν : Measure Pair) σ := by
  have he : TiltLaw.advance τ 0 = Profiles.update τ := by
    ext w
    simp [TiltLaw.advance,TiltLaw.output,addDrift]
  exact he ▸ h.stationary τ 0

theorem energy_change (a b c p q : ℝ) (τ : Time) (w : Pair) :
    energy a b c p q (Profiles.update τ w) = energy a b c p q w.1 +
      (-p/2*gain τ 0 a w + (p-q)/2*gain τ 0 b w + q/2*gain τ 0 c w) := by
  simp [energy,Drift.gap,gain,addDrift]
  ring

end
end KPZ.Jump
