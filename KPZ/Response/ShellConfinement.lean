module

public import KPZ.Response.ShellRadius

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {D l k : ℕ}
    {a b A B M Q K : ℝ} {i : ℤ} {w : List Move}

def ComparisonData.level (d : ComparisonData) (k l : ℕ) := severity d.Z k l + log 3

theorem ComparisonData.level_ge (d : ComparisonData) (k l : ℕ) : 1 ≤ d.level k l :=
  (severity_ge d.confidence k l).trans (le_add_of_nonneg_right (log_nonneg (by norm_num)))

theorem ComparisonData.uniform_mono (d : ComparisonData) (k l : ℕ) (hB : 0 ≤ B) (hb : B ≤ M) :
    d.uniform k l B ≤ d.uniform k l M := by
  have hc := d.constant_pos
  have hs : size d.Z k l B ≤ size d.Z k l M :=
    add_le_add le_rfl (log_le_log (by positivity) (by gcongr))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans (size_ge d.confidence hB k l)) hs
      (zero_le_one.trans d.exponent)) hc.le) (by positivity)

def Confinement (d : ComparisonData) (Q K : ℝ) :=
    ∀ {S : Set ℝ} {y : Input} {D l k : ℕ} {a b A B : ℝ} {i : ℤ} {w : List Move},
    Tested d S y D l → k < D → InWindow S k a b → Segment (read y a b) i w →
    0 ≤ A → 0 ≤ B →
    (∀ M : ℝ, 0 ≤ M → Boxed (dyad k) M i w →
      -earned a b w ≤ (A+Q*d.uniform k l M)*beta (dyad k)) →
    (∃ z, visits i w z ∧ NearZero (dyad k) B z) →
    Boxed (dyad k) (K*(1+B+A+(d.level k l)^d.p)) i w

theorem confinement (hε : d.ε ≤ 1/2) (hQ : 0 ≤ Q) :
    ∃ K : ℝ, 1 ≤ K ∧ Confinement d Q K := by
  obtain ⟨L,hL,hl⟩ := cone_half.distance Range.estimates.window
  let C := (4*Q+12)*L*d.constant*(2:ℝ)^d.γ
  have hl' := zero_lt_one.trans_le hL
  have hc := d.constant_pos
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨F,hF,hf⟩ := log_power_absorb hC (zero_lt_one.trans_le d.exponent)
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨8*L+2*F,by linarith only [hL,hF],?_⟩
  intro S y D l k a b A B i w h hk ha hw hA hB hcost hi
  obtain ⟨j,hj,hm⟩ := farthest k i w
  let M := |(j:ℝ)|/spatialWidth (dyad k)
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) (spatialWidth_pos (dyad_pos _)).le
  have hU := d.uniform_pos k l hM
  have h₁ := h.anchored hε hl hL hk ha hw (add_nonneg hA (mul_nonneg hQ hU.le))
    (hcost M hM hm) hi hM hm hj
  have h₂ := hf (2+M) (d.level k l) (by linarith only [hM]) (d.level_ge k l)
  have h₃ : size d.Z k l M ≤ d.level k l + 2 * log (2+M) :=
    add_le_add le_rfl (by linarith only [log_two_add hM])
  have h₄ := (mul_le_mul_of_nonneg_left (rpow_le_rpow
    (zero_le_one.trans (size_ge d.confidence hM k l)) h₃ (zero_le_one.trans d.exponent))
      hC.le).trans h₂
  have h₅ := rpow_nonneg (zero_le_one.trans (d.level_ge k l)) d.p
  refine hm.mono (dyad_pos _) ?_
  change M ≤ _
  change M ≤ _ at h₁
  unfold ComparisonData.uniform at h₁
  unfold C at h₄
  linarith only [h₁,h₄,hL,hF,hB,mul_le_mul_of_nonneg_right hL hB,
    mul_nonneg hF.le hB,mul_nonneg hF.le hA,mul_nonneg hl'.le hA,mul_nonneg hl'.le h₅]

end Shell

end Coordinates

end Response

end
end KPZ
