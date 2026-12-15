module

public import KPZ.Geodesics.Model

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}

theorem round_tendsto {v : ι → ℝ} (hv : Tendsto v l₀ atTop) (x : ℝ) :
    Tendsto (fun i => ((⌊x*v i⌋:ℤ):ℝ)/v i) l₀ (𝓝 x) := by
  have h := hv.eventually (eventually_gt_atTop 0)
  have h₀ := (tendsto_const_nhds (x := x)).sub (tendsto_const_nhds (x := (1:ℝ))
    |>.div_atTop hv)
  rw [sub_zero] at h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with i hi
    rw [le_div_iff₀ hi,sub_mul,div_mul_cancel₀ _ hi.ne']
    linarith only [Int.lt_floor_add_one (x*v i)]
  filter_upwards [h] with i hi
  exact (div_le_iff₀ hi).mpr (Int.floor_le _)

namespace Model

variable (Y : Model K B R C p r L)

def time (s : ℝ) : ℤ := ⌊s*Y.n⌋
def site (x : ℝ) : ℤ := ⌊x*Y.w⌋
def position (i : ℤ) := (i:ℝ)/Y.w
def stamp (s : ℝ) := (Y.time s:ℝ)/Y.n

theorem positive : 0 < (Y.n:ℝ) := Nat.cast_pos.mpr Y.law.time

theorem positive' : 0 < (Y.n:ℝ≥0) := Nat.cast_pos.mpr Y.law.time

theorem site_mono : Monotone Y.site := fun _ _ h =>
  Int.floor_mono (mul_le_mul_of_nonneg_right h Y.law.width.le)

theorem time_mono : Monotone Y.time := fun _ _ h =>
  Int.floor_mono (mul_le_mul_of_nonneg_right h Y.positive.le)

theorem stamp_strict (h : Y.stamp s < Y.stamp t) : Y.time s < Y.time t :=
  Int.cast_lt.mp ((div_lt_div_iff_of_pos_right Y.positive).mp h)

def score (s t : ℝ) (i o : ℤ) :=
  -Y.amplitude⁻¹ * passage (Y.time s) (Y.time t) i o Y.clocks

theorem score_eq (h : Y.time s < Y.time t) (i o : ℤ) :
    fieldAt Y.field (Y.stamp s) (Y.stamp t)
      ((div_lt_div_iff_of_pos_right Y.positive).mpr (Int.cast_lt.mpr h))
      (Y.position i) (Y.position o) = Y.score s t i o := by
  have hv := field_grid (i := (i,Y.time s,o,Y.time t)) Y.law.time Y.law.width
    Y.amplitude h Y.clocks
  rw [value,Pi.smul_apply,smul_eq_mul,Intrinsic.raw,ite_eq_left h] at hv
  exact hv

end Model

theorem Approaches.time (h : Approaches l₀ X F) :
    Tendsto (fun i => ((X i).n:ℝ)) l₀ atTop :=
  tendsto_natCast_atTop_atTop.comp h.diverges

theorem Approaches.width (h : Approaches l₀ X F) (hB : 1 ≤ B) :
    Tendsto (fun i => (X i).w) l₀ atTop := by
  have hb := zero_lt_one.trans_le hB
  have hw := (spatialWidth_tendsto beta_growth).comp
    (tendsto_natCast_atTop_atTop.comp h.diverges)
  apply tendsto_atTop_mono _ (hw.atTop_div_const hb)
  intro i
  rw [div_le_iff₀ hb,mul_comm]
  exact (X i).width

theorem Approaches.stamp (h : Approaches l₀ X F) (s : ℝ) :
    Tendsto (fun i => (X i).stamp s) l₀ (𝓝 s) := round_tendsto h.time s

theorem Approaches.site (h : Approaches l₀ X F) (hB : 1 ≤ B) (x : ℝ) :
    Tendsto (fun i => (X i).position ((X i).site x)) l₀ (𝓝 x) :=
  round_tendsto (h.width hB) x

theorem Approaches.ordered (h : Approaches l₀ X F) (hst : s < t) :
    ∀ᶠ i in l₀, (X i).time s < (X i).time t := by
  filter_upwards [(h.stamp s).eventually_lt (h.stamp t) hst] with i hi
  exact (X i).stamp_strict hi

theorem Approaches.score (h : Approaches l₀ X F) (hst : s < t) {i o : ι → ℤ}
    (hi : Tendsto (fun j => (X j).position (i j)) l₀ (𝓝 x))
    (ho : Tendsto (fun j => (X j).position (o j)) l₀ (𝓝 y)) :
    Tendsto (fun j => (X j).score s t (i j) (o j)) l₀ (𝓝 (fieldAt F s t hst x y)) := by
  let Q : R4up := ⟨(x,s,y,t),hst⟩
  let q (j : ι) : R4up := if h : (X j).time s < (X j).time t then
    ⟨((X j).position (i j),(X j).stamp s,(X j).position (o j),(X j).stamp t),
      (div_lt_div_iff_of_pos_right (X j).positive).mpr (Int.cast_lt.mpr h)⟩ else Q
  have h₀ : Tendsto q l₀ (𝓝 Q) := by
    apply tendsto_subtype_rng.mpr
    apply (hi.prodMk_nhds ((h.stamp s).prodMk_nhds (ho.prodMk_nhds (h.stamp t)))).congr'
    filter_upwards [h.ordered hst] with j hj
    simp [q,hj]
  apply (h.uniform.eval h₀).congr'
  filter_upwards [h.ordered hst] with j hj
  unfold q
  rw [dite_eq_left hj]
  exact (X j).score_eq hj _ _

theorem Approaches.read (h : Approaches l₀ X F) (hB : 1 ≤ B) (hst : s < t) (x y : ℝ) :
    Tendsto (fun j => (X j).score s t ((X j).site x) ((X j).site y))
      l₀ (𝓝 (fieldAt F s t hst x y)) :=
  h.score hst (h.site hB x) (h.site hB y)

theorem Model.time_diff (Y : Model K B R C p r L) (s t : ℝ) :
    (Y.time t:ℝ)-Y.time s = (Y.stamp t-Y.stamp s)*Y.n := by
  rw [stamp,stamp,← sub_div,div_mul_cancel₀ _ Y.positive.ne']

theorem Approaches.duration (h : Approaches l₀ X F) (hst : s < t) :
    Tendsto (fun i => (Intervals.duration ((X i).time s) ((X i).time t):ℝ)) l₀ atTop := by
  have h₁ := (h.stamp t).sub (h.stamp s)
  apply (h₁.pos_mul_atTop (sub_pos.mpr hst) h.time).congr'
  filter_upwards [h.ordered hst] with i hi
  rw [span (Int.cast_le.mpr hi.le),(X i).time_diff]

end
end KPZ.Geodesics
