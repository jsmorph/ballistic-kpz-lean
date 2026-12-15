module

public import KPZ.Mixing.Linear
public import KPZ.Mixing.Theorem

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium Profiles Real
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw} {ν : FieldLaw}
  {t a b r : ℝ}

def discrete (ρ : ProbabilityMeasure Profile) (m : ℕ) (x : ℤ) (w : Profile) :=
  (Profiles.value (x+m) w - Profiles.value x w) / c ρ m

def normal (σ : LineLaw) (t a : ℝ) (f : Line) := (size σ t)⁻¹ * gap a (a+t) f

@[fun_prop] theorem continuous_normal (σ : LineLaw) (t a : ℝ) : Continuous (normal σ t a) :=
  continuous_const.mul (continuous_gap _ _)

def pairError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) :=
  |(∫ w, f w * g w ∂μ) - (∫ w, f w ∂μ) * ∫ w, g w ∂μ|

theorem pair_bound (hρ : StationarySlopes ρ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ m : ℕ, 0 < m → ∀ r : ℝ, 1 ≤ r →
      ∀ x y : ℤ, r*m ≤ |(x:ℝ)-y| → ∀ g : ℝ → ℝ,
      (∀ z, |g z| ≤ 1) → LipschitzWith 1 g →
        pairError (ρ : Measure Profile) (g ∘ discrete ρ m x) (g ∘ discrete ρ m y) ≤
          C * (1/r)^η := by
  obtain ⟨C,e,hC,he,h⟩ := mixing hρ
  refine ⟨C*2,2*e,by positivity,by positivity,?_⟩
  intro m hm r hr x y hxy g hg hl
  let a : Bool → ℤ := fun i => if i then x else y
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr' := zero_lt_one.trans_le hr
  have ha : Pairwise (fun i j => r*m ≤ |(a i:ℝ)-a j|) := by
    intro i j hij
    cases i <;> cases j <;> simp [a,abs_sub_comm,hxy] at *
  let F : Test m := ⟨fun g₀ => g (g₀ (Fin.last _)),fun _ => hg _,by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (hl.dist_le_mul _ _).trans
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ _) (by positivity)⟩
  have hs := h m (r*m) hm' (le_mul_of_one_le_left (by positivity) hr)
    (fun _ => m) (fun _ => ⟨hm,le_rfl⟩) a ha (fun _ => F)
  have hh : (m:ℝ)/(r*m) = 1/r := by field_simp
  rw [Fintype.card_bool,Nat.cast_ofNat,hh,bias] at hs
  simp only [Fintype.prod_bool] at hs
  exact hs

def length (n : ℕ) (t : ℝ) := ⌊t * spatialWidth n⌋₊

theorem grid_length (hl : Converges ρ κ A W σ ν) (ht : 0 < t) :
    Tendsto (fun j => (length (κ j) t:ℝ) / spatialWidth (κ j)) atTop (𝓝 t) := by
  apply floor_ratio (U := fun j => t*spatialWidth (κ j)) _ hl.width_large
  · apply tendsto_const_nhds.congr'
    filter_upwards [hl.positive] with j hj using
      (mul_div_cancel_right₀ t (spatialWidth_pos (Nat.cast_pos.mpr hj)).ne').symm
  filter_upwards [hl.positive] with j hj using
    mul_nonneg ht.le (spatialWidth_pos (Nat.cast_pos.mpr hj)).le

theorem grid_norm (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν) (ht : 0 < t) :
    Tendsto (fun j => beta (κ j) / c ρ (length (κ j) t)) atTop (𝓝 (size σ t)⁻¹) := by
  have hh := mean_abs hρ hl (grid_length hl ht)
  apply (hh.inv₀ ((regular hρ hl).positive ht).ne').congr'
  filter_upwards [hl.positive] with j hj
  rw [mean_grid ρ hj,inv_div]


theorem grid_at {n : ℕ} (hn : 0 < n) (ρ : ProbabilityMeasure Profile)
    (m : ℕ) (a : ℝ) (w : Profile) :
    (beta n/c ρ m) * gap (Profiles.point n a) (Profiles.point n a + m/spatialWidth n) (scaled n w) =
      discrete ρ m (position n a) w := by
  rw [gap,Profiles.point,← add_div,← Int.cast_natCast (R := ℝ) m,← Int.cast_add,
    scaled_grid hn,scaled_grid hn,discrete]
  have hb := Calibration.beta_pos n
  rw [← sub_div,div_mul_div_comm,mul_comm (c ρ m)]
  exact mul_div_mul_left _ _ hb.ne'

theorem separated (hl : Converges ρ κ A W σ ν) (ht : 0 < t) (hr : r*t < |a-b|) :
    ∀ᶠ j : ℕ in atTop, 0 < length (κ j) t ∧
      r*length (κ j) t ≤ |(position (κ j) a:ℝ)-position (κ j) b| := by
  have hw := grid_length hl ht
  have hh := (hw.const_mul r).eventually_lt (((hl.point a).sub (hl.point b)).abs) hr
  filter_upwards [hl.positive,hh,hw.eventually (lt_mem_nhds ht)] with j hj hs hp
  have hv : 0 < spatialWidth (κ j) := spatialWidth_pos (Nat.cast_pos.mpr hj)
  rw [Profiles.point,Profiles.point,← sub_div,abs_div,abs_of_pos hv,← mul_div_assoc,
    div_lt_div_iff_of_pos_right hv] at hs
  have hm := (lt_div_iff₀ hv).mp hp
  rw [zero_mul] at hm
  exact ⟨Nat.cast_pos.mp hm,hs.le⟩

end
end KPZ.Mixing
