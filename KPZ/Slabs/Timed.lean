module

public import KPZ.Slabs.Rounding
public import KPZ.Intrinsic.Limits

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {t u : Time} {F : Passage} {η : ℝ} {ν : FieldLaw} {n k : ℕ}
  {r : ℕ → ℝ≥0} {T : ℝ≥0}
open Comparison.Endpoint

def base (x : ℝ≥0) := field (index x) (spatialWidth (index x)) (beta (index x))

def fieldLaw (n : ℕ) := law n (spatialWidth n) (beta n)

def sample (t : Time) (x : ℝ≥0) (ρ : Timeline) :=
  ((seed 0 (ρ (0,t.val*x)) : ℝ)-speed*(t.val*x))/beta x

@[fun_prop] theorem measurable_sample (t : Time) (x : ℝ≥0) : Measurable (sample t x) := by
  unfold sample
  fun_prop

theorem integral_sample (f : BoundedContinuousFunction ℝ ℝ) (hT : 0 < T) (x : ℝ≥0) :
    (∫ ω, f (scaledHeight T x ω) ∂clocks (T*x)) =
      ∫ ρ, f (sample ⟨T,hT⟩ x ρ) ∂process := by
  let g (ω : Slice) := f (((seed 0 ω:ℝ)-speed*((T:ℝ)*x))/beta x)
  have hm : Measurable g := by unfold g; fun_prop
  have hd : duration 0 (T*x : ℝ) = T*x := by
    ext
    rw [Comparison.Endpoint.span (by positivity),sub_zero,NNReal.coe_mul]
  have hl := clock_law 0 (T*x : ℝ)
  rw [hd] at hl
  simp only [scaledHeight,height_reversal,Function.comp_apply,NNReal.coe_mul]
  exact (integral_preserving (reverse_clocks _) hm).trans (integral_preserving hl hm).symm

theorem monotone_seed {s u : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) :
    ∀ᵐ ρ ∂process, seed 0 (ρ (0,s)) ≤ seed 0 (ρ (0,u)) := by
  filter_upwards [concat hs hu,(clock_law 0 u).quasiMeasurePreserving.ae (finite_depth _)]
    with ρ hj hd
  rw [hj] at hd ⊢
  exact ciSup_le fun B => (best_mono (List.sublist_append_left _ _) 0).trans ((hd 0).le_seed B)

theorem sandwich (t : Time) (x : ℝ≥0) :
    ∀ᵐ ρ ∂process,
      factor x * Free.best (cut t 0 x) (beta (index x)) ρ - margin x ≤ sample t x ρ ∧
      sample t x ρ ≤ factor x * Free.best (cut t 1 x) (beta (index x)) ρ + margin x := by
  have hp : 0 ≤ t.val*x := mul_nonneg (le_of_lt t.2) x.coe_nonneg
  have hl : (cut t 0 x:ℝ) ≤ t.val*x := by simpa only [cut,add_zero] using Nat.floor_le hp
  have hu : t.val*x ≤ (cut t 1 x:ℝ) := by simpa [cut] using (Nat.lt_floor_add_one (t.val*x)).le
  have he : (cut t 1 x:ℝ) = (cut t 0 x:ℝ)+1 := by simp [cut]
  filter_upwards [monotone_seed (Nat.cast_nonneg _) hl, monotone_seed hp hu]
    with ρ h₀ h₁
  have hl' : (seed 0 (ρ (0,cut t 0 x)):ℝ) ≤ seed 0 (ρ (0,t.val*x)) := by exact_mod_cast h₀
  have hu' : (seed 0 (ρ (0,t.val*x)):ℝ) ≤ seed 0 (ρ (0,cut t 1 x)) := by exact_mod_cast h₁
  have hb := beta_pos x
  have hb' := beta_pos (index x)
  simp only [sample,Free.best,factor,margin]
  constructor <;> field_simp
  · linarith only [hl',mul_le_mul_of_nonneg_left hu speed_pos.le,congrArg (speed * ·) he]
  · linarith only [hu',mul_le_mul_of_nonneg_left hl speed_pos.le,congrArg (speed * ·) he]

end
end KPZ.Slabs
