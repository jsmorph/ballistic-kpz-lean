module

public import KPZ.Profiles.Ascoli

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

abbrev Time := Ioi (0:ℝ)
abbrev Curve := C(Time,ℝ)
def unitTime : Time := ⟨1,zero_lt_one⟩

scoped instance : LocallyCompactSpace Time := isOpen_Ioi.locallyCompactSpace

def stretch (n : ℕ) (x : Time) : ℝ≥0 := n * x.val.toNNReal

@[simp]
theorem stretch_val (n : ℕ) (x : Time) : (stretch n x : ℝ) = n*x.val := by
  simp [stretch,Real.coe_toNNReal _ x.property.le]

theorem stretch_pos (hn : 0 < n) (x : Time) : 0 < stretch n x := by
  rw [← NNReal.coe_pos,stretch_val]
  exact mul_pos (Nat.cast_pos.mpr hn) x.property

theorem stretch_le (n : ℕ) {x y : Time} (h : x ≤ y) :
    stretch n x ≤ stretch n y := mul_le_mul_of_nonneg_left
  (Real.toNNReal_le_toNNReal h) (Nat.cast_nonneg n)

theorem stretch_large (x : Time) : Tendsto (fun n : ℕ => stretch n x) atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually_ge_atTop ((t:ℝ)/x.val)] with n hn
  rw [← NNReal.coe_le_coe,stretch_val]
  exact (div_le_iff₀ x.property).mp hn

structure Scale (X : ℝ≥0 → ℝ) : Prop where
  pos : ∀ {s}, 0 < s → 0 < X s
  cont : ∀ {s}, 0 < s → ContinuousAt X s
  mono : ∀ {s t}, 0 < s → s ≤ t → X s ≤ X t
  ratio : ∀ {s t : ℝ≥0}, 0 < s → s ≤ t → (s:ℝ) / t ≤ X s / X t

theorem amplitude : Scale beta :=
  ⟨fun {_} _ => beta_pos _,beta_continuous,beta_mono,beta_ratio⟩

theorem width : Scale spatialWidth :=
  ⟨spatialWidth_pos,spatialWidth_continuous,spatialWidth_mono,
    fun hs hst => (spatialWidth_ratio hs hst).1⟩

variable {X : ℝ≥0 → ℝ} {g : Curve} {y₁ y₂ : Time}

def Scale.curve (hX : Scale X) (n : ℕ) : Curve where
  toFun x := X (stretch n x) / X n
  continuous_toFun := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [stretch,continuous_const]
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ContinuousAt.div_const
    exact (hX.cont (stretch_pos hn x)).comp (f := stretch n)
      (by unfold stretch; fun_prop)

theorem Scale.curve_mono (hX : Scale X) (hn : 0 < n) (h : y₁ ≤ y₂) :
    hX.curve n y₁ ≤ hX.curve n y₂ :=
  div_le_div_of_nonneg_right (hX.mono (stretch_pos hn _) (stretch_le n h))
    (hX.pos (Nat.cast_pos.mpr hn)).le

theorem Scale.cross (hX : Scale X) (hn : 0 < n) (h : y₁ ≤ y₂) :
    y₁.val*hX.curve n y₂ ≤ y₂.val*hX.curve n y₁ := by
  have he := (div_le_div_iff₀ (NNReal.coe_pos.mpr (stretch_pos hn y₂))
    (hX.pos (stretch_pos hn y₂))).mp (hX.ratio (stretch_pos hn _) (stretch_le n h))
  rw [stretch_val,stretch_val] at he
  dsimp only [curve,ContinuousMap.coe_mk]
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (hX.pos (Nat.cast_pos.mpr hn)).le
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ)<n)
  linarith only [he]

@[simp]
theorem Scale.curve_one (hX : Scale X) (hn : 0 < n) : hX.curve n unitTime = 1 := by
  have h : stretch n unitTime = n := by simp [stretch,unitTime]
  change X _ / X n = _
  rw [h,div_self (hX.pos (Nat.cast_pos.mpr hn)).ne']

theorem Scale.range (hX : Scale X) (hn : 0 < n) (x : Time) :
    min 1 x.val ≤ hX.curve n x ∧ hX.curve n x ≤ max 1 x.val := by
  rcases le_total x unitTime with h|h
  · have hl := hX.cross hn h
    have hu := hX.curve_mono hn h
    rw [hX.curve_one hn] at hl hu
    exact ⟨(min_le_right _ _).trans (by simpa [unitTime] using hl), hu.trans (le_max_left _ _)⟩
  · have hu := hX.cross hn h
    have hl := hX.curve_mono hn h
    rw [hX.curve_one hn] at hl hu
    exact ⟨(min_le_left _ _).trans hl, le_trans (by simpa [unitTime] using hu) (le_max_right _ _)⟩

theorem Scale.near (hX : Scale X) (hn : 0 < n) (x y : Time) :
    dist (hX.curve n y) (hX.curve n x) ≤ max 1 x.val / x.val * dist y x := by
  have h₁ := (hX.range hn x).2
  change _ ≤ _ * dist y.val x.val
  rw [Real.dist_eq,Real.dist_eq,div_mul_eq_mul_div,le_div_iff₀ x.property]
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hX.curve_mono hn h)),
      abs_of_nonneg (sub_nonneg.mpr (show x.val ≤ y.val from h))]
    linarith only [hX.cross hn h,mul_le_mul_of_nonneg_left h₁
      (sub_nonneg.mpr (show x.val ≤ y.val from h))]
  · rw [abs_of_nonpos (sub_nonpos.mpr (hX.curve_mono hn h)),
      abs_of_nonpos (sub_nonpos.mpr (show y.val ≤ x.val from h))]
    linarith only [hX.cross hn h,mul_le_mul_of_nonneg_left h₁
      (sub_nonneg.mpr (show y.val ≤ x.val from h))]

theorem Scale.bounds (hX : Scale X) : LocalBounds hX.curve := by
  intro x
  have hx : 0 < x.val := x.property
  refine ⟨1,max (max 1 x.val) (max 1 x.val / x.val),zero_lt_one,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hf := hX.range hn x
  rw [abs_of_nonneg (le_trans (by positivity) hf.1)]
  exact ⟨hf.2.trans (le_max_left _ _),fun y _ =>
    (hX.near hn x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩

theorem Scale.limits (hX : Scale X) (hk : Tendsto κ atTop atTop)
    (hf : Tendsto (fun j => hX.curve (κ j)) atTop (𝓝 g)) :
    g unitTime = 1 ∧ (∀ x : Time, 0 < g x) ∧ Monotone g ∧
      ∀ x y : Time, x ≤ y → x.val*g y ≤ y.val*g x := by
  have ht (x : Time) := ((continuous_eval_const x).tendsto g).comp hf
  have hn := hk.eventually (eventually_gt_atTop 0)
  refine ⟨tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr'
    (hn.mono fun j hj => (hX.curve_one hj).symm)),fun x => ?_,fun x y h => ?_,fun x y h => ?_⟩
  · exact lt_of_lt_of_le (lt_min zero_lt_one x.property)
      (ge_of_tendsto (ht x) (hn.mono fun j hj => (hX.range hj x).1))
  · exact le_of_tendsto_of_tendsto (ht _) (ht _) (hn.mono fun j hj => hX.curve_mono hj h)
  · exact le_of_tendsto_of_tendsto ((ht _).const_mul x.val) ((ht _).const_mul y.val)
      (hn.mono fun j hj => hX.cross hj h)

end
end KPZ.Profiles
