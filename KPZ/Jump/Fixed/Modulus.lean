module

public import KPZ.Jump.Fixed.Radius
public import KPZ.Modulus.Theorem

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

namespace Fixed

theorem gap_small (hu : 20 ≤ u) : 20*gapSize u ≤ 1 := by
  have hp : 0 < u := by linarith
  rw [gapSize_eq,mul_one_div,div_le_one (by positivity)]
  exact hu.trans (le_self_pow₀ (by linarith) (by decide))

theorem log_gap (hu : 20 ≤ u) : log (1/(20*gapSize u)) ≤ level u := by
  have hp : 0 < u := by linarith
  have hg := gapSize_pos hp
  have hi : 1/(20*gapSize u) ≤ u^72 := by
    rw [gapSize_eq]
    field_simp
    norm_num
  refine (Real.log_le_log (by positivity) hi).trans ?_
  rw [log_pow,level]
  push_cast
  linarith only [log_nonneg (show 1 ≤ u by linarith)]

theorem oscillation_error (hC : 0 < C) (hp : 0 ≤ p) (hD : 0 < D) (hq : 1 ≤ q) :
    ∀ᶠ u : ℝ in atTop,
      C*√(20*gapSize u)*(radius D q u + level u + log (1/(20*gapSize u)))^p ≤ fluct u := by
  filter_upwards [level_large,eventually_ge_atTop (20:ℝ),
    polylog (q*p) (by positivity : 0 < C*√20*(D+2)^p) (by norm_num : 0 < (241:ℝ))
      zero_lt_one] with u hv hu he
  rw [rpow_one] at he
  have h := zero_lt_one.trans_le hv
  have hu' : 0 < u := by linarith
  have hg := gapSize_pos hu'
  have hl := log_nonneg ((one_le_div (by positivity)).mpr (gap_small hu))
  have hw := (Real.rpow_le_rpow_of_exponent_le hv hq)
  rw [rpow_one] at hw
  have hm : radius D q u + level u + log (1/(20*gapSize u)) ≤ (D+2)*level u^q := by
    unfold radius
    linarith only [hw,log_gap hu]
  have ha : 0 < radius D q u := by unfold radius;positivity
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm hp)
    (by positivity : 0 ≤ C*√(20*gapSize u))).trans ?_
  rw [sqrt_mul (by norm_num),gap_sqrt hu',Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul h.le,fluct]
  change C * (√20 * (1 / u^36)) * ((D+2)^p * level u^(q*p)) ≤ _
  field_simp
  exact he

theorem oscillation (h : Normalized σ ν) (s t : Time) (hD : 0 < D) (hq : 1 ≤ q) :
    ∀ᶠ u : ℝ in atTop, 2 ≤ radius D q u →
      ∀ τ : Time, τ.val ∈ Icc s.val t.val →
        Except (ν : Measure Passage) (error u)
          (Modulus.Endpoints 0 τ.val τ.property (radius D q u) (20*gapSize u) (fluct u)) := by
  obtain ⟨C,p,hC,hp,hm⟩ := Modulus.endpoints h.field h.shape s t
  filter_upwards [level_large,level_error C,eventually_ge_atTop (20:ℝ),
    oscillation_error (zero_lt_one.trans_le hC) (zero_le_one.trans hp) hD hq] with
      u hv he hu ha hr τ ht
  have hg : 0 < gapSize u := gapSize_pos (by linarith)
  apply ((hm 0 _ τ.property (by simpa using ht.1) (by simpa using ht.2) _ _ _
    hr hv (by positivity) (gap_small hu)).mono he).imp
  intro F hF x y z hx hy hz hxy
  have hi := hF x y z hx hy hz hxy
  exact ⟨hi.1.trans ha,hi.2.trans ha⟩

end Fixed

end
end KPZ.Jump
