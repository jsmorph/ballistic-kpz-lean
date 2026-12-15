module

public import KPZ.Geodesics.Optimizer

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
  {a₀ d₀ u₀ v₀ w₀ : ℤ} {Z : ℤ → ℤ}
  {v : ℝ} {Y : Model K B R C p r L}

def Optimal (Y : Model K B R C p r L) (s t x y : ℝ) (Z : ℤ → ℤ) :=
  Problem gridTimes (horizon K Y.n) (radius K B) (Y.time s) (Y.time t) (Y.site x) (Y.site y)
    Y.clocks ∧ Optimizer Y.clocks (Y.time s) (Y.time t) (Y.site x) (Y.site y) Z

def path (Y : Model K B R C p r L) (s t x y : ℝ) := Classical.epsilon (Optimal Y s t x y)

def trace (Y : Model K B R C p r L) (s t x y u : ℝ) :=
  Y.position (path Y s t x y (Y.time u))

theorem Approaches.optimal (h : Approaches l₀ X F) (hB : 1 ≤ B) (hi : Interior K s t x y) :
    ∀ᶠ i in l₀, Optimal (X i) s t x y (path (X i) s t x y) := by
  filter_upwards [h.compact hB hi,h.feasible hB hi] with j hc hf
  obtain ⟨Z,hZ⟩ := optimizer (X j).regular.coherent (Route.strict hc.time hf)
  exact Classical.epsilon_spec ⟨Z,Problem.fixed hc hf,hZ⟩

theorem Model.scale (Y : Model K B R C p r L) (hK : 1 ≤ K) :
    spatialWidth (horizon K Y.n) ≤ K*B*Y.w := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have h₁ := compare_width (Y.positive'.trans_le (horizon_ge hK _)) Y.positive' hk
    (by rw [horizon_cast,NNReal.coe_natCast])
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left Y.width (Nat.cast_nonneg K))

theorem Optimal.location (h : Optimal Y s t x y Z) (hR : 1 ≤ R)
    (hK : 1 ≤ K) (hu : u ∈ Icc s t) :
    |Y.position (Z (Y.time u))| ≤ R*(K*B) := by
  have he := h.2.near h.1 Y.regular.localized (Y.time_mono hu.1) (Y.time_mono hu.2)
  rw [Model.position,abs_div,abs_of_pos Y.law.width,div_le_iff₀ Y.law.width,mul_assoc]
  exact le_trans he (mul_le_mul_of_nonneg_left (Y.scale hK) (zero_le_one.trans hR))

theorem Optimal.motion (h : Optimal Y s t x y Z) (hr : 1 ≤ r)
    (hu : s ≤ u) (hv : v ≤ t) (h₀ : Y.time u < Y.time v) :
    |(Z (Y.time v):ℝ)-Z (Y.time u)| ≤
      C*bracket (horizon K Y.n) (duration (Y.time u) (Y.time v)) r^p*
        spatialWidth (duration (Y.time u) (Y.time v)) := by
  have hp := h.2.portion (Y.time_mono hu) h₀ (Y.time_mono hv)
  have h₁ := (Y.regular.motion h.1 hp
    ⟨mul_nonneg zero_le_two (beta_pos _).le,
      mul_nonneg (zero_le_one.trans hr) (beta_pos _).le⟩).1
  have ht : 1 ≤ duration (Y.time u) (Y.time v) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_one,span (Int.cast_le.mpr h₀.le)]
    exact_mod_cast (show 1 ≤ Y.time v-Y.time u by omega)
  rwa [show spanScale (Y.time u) (Y.time v) = _ from max_eq_right ht] at h₁

theorem Optimal.score_sum (h : Optimal Y s t x y Z)
    (ha : s ≤ a) (hb : a ≤ b) (hc : b ≤ c) (ht : c ≤ t) :
    Y.score a c (Z (Y.time a)) (Z (Y.time c)) =
      Y.score a b (Z (Y.time a)) (Z (Y.time b)) +
      Y.score b c (Z (Y.time b)) (Z (Y.time c)) := by
  unfold Model.score
  rw [← mul_add,h.2.chain (Y.time_mono ha) (Y.time_mono hb) (Y.time_mono hc) (Y.time_mono ht)]

end
end KPZ.Geodesics
