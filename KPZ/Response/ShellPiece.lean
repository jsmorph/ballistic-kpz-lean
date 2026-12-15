module

public import KPZ.Response.ShellCost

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

structure ComparisonData where
  ε : ℝ
  C : ℝ
  p : ℝ
  Z : ℝ
  c : ℝ
  γ : ℝ
  pos : 0 < ε
  small : ε ≤ 1
  large : 1 ≤ C
  exponent : 1 ≤ p
  confidence : 1 ≤ Z
  growth : 0 < c
  decay : 0 < γ
  scale : ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → c*((t:ℝ)/s)^(4*γ) ≤ beta t/beta s

namespace ComparisonData

def base (d : ComparisonData) (k l : ℕ) (B H : ℝ) :=
  overhead * charge d.C (logFactor d.Z) d.p d.c d.γ *
    (size d.Z k l B)^d.p * beta (dyad k) * (H/dyad k)^d.γ

def ratio (d : ComparisonData) (j k : ℕ) := ((dyad j:ℝ)/dyad k)^d.γ

variable {d : ComparisonData} {S : Set ℝ} {y : Input} {σ : Bool}
    {D j k l : ℕ} {a b B H : ℝ}

theorem base_pos (d : ComparisonData) (k l : ℕ) (hB : 0 ≤ B) (hH : 0 < H) :
    0 < d.base k l B H := by
  have h₁ := zero_lt_one.trans_le overhead_one
  have h₂ := charge_pos d.large (logFactor_pos d.confidence) d.exponent d.growth d.decay
  have h₃ := zero_lt_one.trans_le (size_ge d.confidence hB k l)
  have h₄ := beta_pos (dyad k)
  have h₅ := NNReal.coe_pos.mpr (dyad_pos k)
  unfold base
  positivity

theorem ratio_pos (d : ComparisonData) (j k : ℕ) : 0 < d.ratio j k := by
  have hj := NNReal.coe_pos.mpr (dyad_pos j)
  have hk := NNReal.coe_pos.mpr (dyad_pos k)
  unfold ratio
  positivity

theorem piece (hy : Sampled S y) (h : Controlled S d.ε d.C d.p d.Z D l y)
    (hk : k < D) (hj : j ≤ k) (ht : (strip S j σ).Span a b)
    (hB : 0 ≤ B) (hH : 1 ≤ H) (hb : b-a ≤ H) :
    EstimateOn y d.ε (dyad k) B a b (d.base k l B H * d.ratio j k) := by
  let t := spanScale a b
  have ht₁ : 1 ≤ t := le_max_left _ _
  have ht₀ := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht₁)
  have hd : b-a ≤ dyad j := by
    have hi := ht.start
    have he := ht.stop
    cases σ <;> simp [strip,dyad] at hi he ⊢ <;> linarith [(Nat.cast_nonneg (α := ℝ) (lower j))]
  have ht₂ : t ≤ dyad j := max_le (dyad_ge j)
    (NNReal.coe_le_coe.mp (by rw [span ht.time.le]; exact hd))
  have ht₃ : (t:ℝ) ≤ H := by
    rw [show (t:ℝ) = max (1:ℝ) (duration a b:ℝ) by simp [t,spanScale],span ht.time.le]
    exact max_le hH hb
  let A := logFactor d.Z
  let P := size d.Z k l B
  let R := P + A*log ((dyad k:ℝ)/t)
  have hA : 0 < A := logFactor_pos d.confidence
  have hP : 1 ≤ P := size_ge d.confidence hB _ _
  have hR : 1 ≤ R := hP.trans (le_add_of_nonneg_right (mul_nonneg hA.le
    (log_nonneg ((one_le_div ht₀).mpr (NNReal.coe_le_coe.mpr (ht₂.trans (dyad_mono hj)))))))
  have h₁ : d.C*R ≤ d.C*R^d.p*beta t := by
    refine (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans d.large)).trans
      (le_mul_of_one_le_right (by have := d.large; have := hR; positivity) (beta_one_le t))
    simpa using rpow_le_rpow_of_exponent_le hR d.exponent
  have h₂ := (one_le_mul_of_one_le_of_one_le d.large hR).trans h₁
  have h₃ := cost d.large hA d.exponent hP d.growth d.decay ht₁ ht₂ (dyad_mono hj) ht₃
    (d.scale _ _ ht₁ (ht₂.trans (dyad_mono hj)))
  refine (capacity hy ht.left ht.right ht.time d.pos.le h₂ ?_).mono ?_
  · intro i hi o
    exact ((h j (hj.trans_lt hk) σ) ht i o R (Or.inl
      (by simpa only [strip,Zone.weightAt,Int.cast_zero,sub_zero,R,P,A,t,dyad] using
        weight_price d.confidence hB hj (zero_lt_one.trans_le ht₁) ht₂ hi l))).mono h₁ le_rfl
  unfold base ratio
  exact (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans overhead_one)).trans_eq
    (by unfold P A; ring)

end ComparisonData

end Shell

end Coordinates

end Response

end
end KPZ
