module

public import KPZ.Jump.Fixed.Local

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

def level (u : ℝ) := 241*log u
def radius (C p u : ℝ) := C*(level u)^p
def error (u : ℝ) := 1/u^240

theorem level_large : ∀ᶠ u : ℝ in atTop, 1 ≤ level u := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with u hu
  unfold level
  linarith

theorem level_error (C : ℝ) :
    ∀ᶠ u : ℝ in atTop, C*exp (-(level u)) ≤ error u := by
  filter_upwards [eventually_ge_atTop C,eventually_gt_atTop (0:ℝ)] with u hu hp
  rw [level,error,exp_neg,show (241:ℝ) = ↑(241:ℕ) by norm_num,exp_nat_mul,exp_log hp,
    pow_succ]
  field_simp
  exact hu

theorem radius_le (hC : 0 < C) (p : ℝ) :
    ∀ᶠ u : ℝ in atTop, radius C p u ≤ u := by
  simpa only [radius,level,rpow_one] using polylog p hC (by norm_num : 0 < (241:ℝ)) zero_lt_one

theorem radius_ge (hC : 0 < C) (hp : 1 ≤ p) :
    ∀ᶠ u : ℝ in atTop, C ≤ radius C p u := by
  filter_upwards [level_large] with u hu
  exact le_mul_of_one_le_right hC.le (Real.one_le_rpow hu (zero_le_one.trans hp))

theorem bound_time (h : Normalized σ ν) (t : Time) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ D q : ℝ, C ≤ D → p ≤ q →
      ∀ᶠ u : ℝ in atTop, ∀ τ : Time, τ.val ≤ t.val → ∀ y : ℝ,
        Except (σ.prod ν : Measure Pair) (error u) (Captured τ (|y| + radius D q u / 2) y) := by
  let T : ℝ≥0 := ⟨t.val,t.property.le⟩
  obtain ⟨C,p,hC,hp,hb⟩ := h.bounds 0 T
  have ht := canonicalWidth_pos t
  have hC' := zero_lt_one.trans_le hC
  refine ⟨max 1 (2*C*canonicalWidth t),p,le_max_left _ _,hp,?_⟩
  intro D q hD hq
  filter_upwards [level_large,level_error C] with u hu he τ hτ y
  apply ((hb τ hτ y _ hu).mono he).imp
  intro w hw
  have hv : Bound canonicalHeight canonicalWidth C p τ (level u) w y := by
    simpa [addDrift] using hw 0 (LipschitzWith.const (0:ℝ)) y
      (by simpa using (canonicalWidth_pos τ).le)
  apply captured hv
  apply add_le_add le_rfl
  have hu' := zero_lt_one.trans_le hu
  have hw' : canonicalWidth τ ≤ canonicalWidth t :=
    Real.rpow_le_rpow τ.property.le hτ (by norm_num : 0 ≤ (2:ℝ)/3)
  have hD' := (zero_le_one.trans (le_max_left _ _)).trans hD
  have hd := (le_max_right 1 _).trans hD
  have hi := Real.rpow_le_rpow_of_exponent_le hu hq
  unfold radius
  calc
    _ ≤ C*(level u)^p*canonicalWidth t := by gcongr
    _ = 2*C*canonicalWidth t*(level u)^p/2 := by ring
    _ ≤ _ := by gcongr

end Fixed

end
end KPZ.Jump
