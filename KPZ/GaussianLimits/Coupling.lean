module

public import KPZ.GaussianLimits.Input
public import KPZ.Profiles.Discrete

@[expose] public section

namespace KPZ.GaussianLimits

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Profiles KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Equilibrium.Profile} {κ : ℕ → ℕ} {A W : Curve}
  {σ : LineLaw} {ν : FieldLaw} {D V : ℝ≥0}
open Interpolation Calibration Intervals Fields

abbrev Space := Line × Timeline

abbrev experiment (σ : LineLaw) := (σ : Measure Line).prod process

def coupling (V D : ℝ≥0) (n : ℕ) : Space → Response.Heights × Slice :=
  Prod.map (steps V D (spatialWidth n)) (fun ω => reverse (ω (-(n:ℝ),0)))

def scene (V D : ℝ≥0) (n : ℕ) : Space → Pair :=
  Prod.map (input V D n) (Intrinsic.field n (spatialWidth n) (beta n))

def sceneLaw (σ : LineLaw) (V D : ℝ≥0) (n : ℕ) :=
  (σ.map (input V D n)).prod (env n)

theorem coupling_law (h : Brownian.Law σ D) (hD : 0 < D) (V : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (coupling V D n) (experiment σ) (Response.sampleLaw V n) := by
  have hp := (reverse_clocks n).comp (past_clock n)
  simp only [NNReal.coe_natCast] at hp
  exact (steps_law h hD V (Response.width_pos_nat hn)).prod hp

theorem scene_law (σ : LineLaw) (V D : ℝ≥0) (n : ℕ) :
    MeasurePreserving (scene V D n) (experiment σ) (sceneLaw σ V D n) :=
  (show MeasurePreserving (input V D n) (σ : Measure Line) (σ.map (input V D n)) from
    ⟨measurable_input _ _ _,ProbabilityMeasure.toMeasure_map _ |>.symm⟩).prod
    (show MeasurePreserving (Intrinsic.field n (spatialWidth n) (beta n)) process (env n)
      from ⟨Intrinsic.measurable_field _ _ _,rfl⟩)

theorem scene_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (h : Brownian.Law σ D) (hV : 0 < V) (hD : 0 < D)
    (hv : Response.VarianceRate (Response.stationaryLaw ρ) V) :
    Tendsto (fun j => sceneLaw σ V D (κ j)) atTop (𝓝 (σ.prod ν)) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((input_limit hρ hl h hV hD hv).prodMk_nhds hl.kernel)

def reward (n : ℕ) (X : Response.Heights × Slice) (i : ℤ) : ℝ :=
  (Response.walk i X.1 + score0 0 i (reverse X.2) - speed*n) / beta n

private theorem kernel_line {n : ℕ} (hn : 0 < n) (V D : ℝ≥0) (P : Space) (x : ℝ) :
    fieldAt (rewind (scene V D n P)).2 0 1 zero_lt_one x 0 =
      line (spatialWidth n*x) (fun i =>
        (score0 0 i (reverse (coupling V D n P).2) - speed*n)/beta n) := by
  have hs : Profiles.steps n unitTime = n := by simp [Profiles.steps,stretch,unitTime]
  have ht : stepTime n unitTime = unitTime := Subtype.ext (by
    rw [stepTime_val hn (hs.symm ▸ hn),hs,div_self (Nat.cast_pos.mpr hn).ne'];rfl)
  have he := Profiles.kernel_line hn (hs.symm ▸ hn) (0,P.2) 0 x
  have hω : reverse (coupling V D n P).2 = past n (0,P.2) := by
    funext B
    simp [coupling,past,reverse]
  rw [hω]
  rw [ht,hs,Int.cast_zero,zero_div] at he
  exact he

theorem offer_line {n : ℕ} (hn : 0 < n) (V D : ℝ≥0) {P : Space}
    (hp : P.1 0 = 0) (x : ℝ) :
    offer unitTime (rewind (scene V D n P)) 0 x =
      line (spatialWidth n*x) (reward n (coupling V D n P)) := by
  have he (i : ℤ) : Response.walk i (coupling V D n P).1 =
      amplitude V D (spatialWidth n)*P.1 (node (spatialWidth n) i) := by
    change Response.walk i (steps V D (spatialWidth n) P.1) = _
    rw [walk_steps,hp,sub_zero]
  change input V D n P.1 x + fieldAt (rewind (scene V D n P)).2 0 1 zero_lt_one x 0 = _
  rw [kernel_line hn]
  simp only [input,polygon,ContinuousMap.smul_apply,ContinuousMap.coe_mk,smul_eq_mul,
    reward,he,line,factor]
  ring

theorem restricted_eq {n m : ℕ} (hn : 0 < n) (V D : ℝ≥0) {P : Space} (hp : P.1 0 = 0)
    {a : ℝ}
    (hu : ∀ i : ℤ, |(i:ℝ)| ≤ 1 + spatialWidth n*m → reward n (coupling V D n P) i ≤ a)
    (hl : ∃ i : ℤ, |(i:ℝ)| ≤ m*spatialWidth n ∧ a ≤ reward n (coupling V D n P) i) :
    restricted m unitTime (rewind (scene V D n P)) 0 = a := by
  have hw := Response.width_pos_nat hn
  apply le_antisymm
  · apply restricted_le
    intro x hx
    rw [offer_line hn V D hp]
    have h₁ := hu _ (Intrinsic.corner_size hw (.inl rfl) hx)
    have h₂ := hu _ (Intrinsic.corner_size hw (.inr rfl) hx)
    rw [line,smul_eq_mul,smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (Int.fract_lt_one _).le))
      (mul_le_mul_of_nonneg_left h₂ (Int.fract_nonneg _))).trans_eq (by ring)
  obtain ⟨i,hi,he⟩ := hl
  have hi' : |(i:ℝ)/spatialWidth n| ≤ m := by rw [abs_div,abs_of_pos hw,div_le_iff₀ hw];exact hi
  apply le_trans _ (le_restricted _ _ _ hi')
  rw [offer_line hn V D hp,mul_div_cancel₀ _ hw.ne',line_int]
  exact he

end
end KPZ.GaussianLimits
