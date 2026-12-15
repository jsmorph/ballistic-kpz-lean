module

public import KPZ.Geodesics.Theorem

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Free

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {η E : ℝ}

structure Growth (c η : ℝ) : Prop where
  factor : 0 < c
  exponent : 0 < η
  lower : ∀ y z : ℝ, 0 < y → y ≤ z → z ≤ 1 →
    c * (z/y)^(1+η) * loss y ≤ loss z

theorem growth : ∃ c η : ℝ, Growth c η := by
  obtain ⟨c,η,hc,hη,h⟩ := superlinear_loss
  exact ⟨c,η,hc,hη,h⟩

theorem half : Cone (1/2) := ⟨by norm_num,by norm_num⟩

theorem Growth.cost (hg : Growth c η) (ht : 0 < T) (hz : |z/T| ≤ 1/2) :
    c * (|z|/spatialWidth T)^(1+η) * beta T ≤ c * beta T + bill (1/2) T z := by
  have he := hg.exponent
  have hc := hg.factor
  have hb := beta_pos T
  have hw := angularWidth_pos ht
  have h₀ := NNReal.coe_pos.mpr ht
  have hd : |z|/spatialWidth T = |z/T|/angularWidth T := by
    rw [abs_div,abs_of_pos h₀,div_div,spatialWidth]
  rw [hd]
  rcases le_or_gt |z/T| (angularWidth T) with h|h
  · have hl := rpow_le_rpow (by positivity : 0 ≤ |z/T|/angularWidth T)
      ((div_le_one hw).mpr h) (by positivity : 0 ≤ 1+η)
    rw [one_rpow] at hl
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le hl) hb.le).trans
      (le_add_of_nonneg_right (half.bill_nonneg h₀.le _))
  have hu : beta T/(T:ℝ) ≤ loss 1 :=
    le_of_not_gt fun h' => (h.trans_le (hz.trans half.lt.le)).ne (width_one h'.le)
  have hl := hg.lower _ _ hw h.le (hz.trans half.lt.le)
  rw [loss_abs] at hl
  refine le_add_of_nonneg_of_le (mul_nonneg hc.le hb.le) ?_
  rw [bill_inside hz,← angularWidth_loss ht hu,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hl h₀.le

def decay (D c η : ℝ) := c / (2*D*D^(1+η))

theorem Growth.decay_pos (hg : Growth c η) (hD : 0 < D) : 0 < decay D c η := by
  have := hg.factor
  unfold decay
  positivity

theorem Growth.upper (hg : Growth c η) (hD : 0 < D) (hw : 0 < w) (ha : 0 < α)
    (ht : 0 < T) (h₁ : spatialWidth T ≤ D*w)
    (h₂ : α ≤ D*beta T) (h₃ : beta T ≤ D*α) (hE : 0 ≤ E)
    (hz : |z/T| ≤ 1/2) (hh : (1-1/2)*bill (1/2) T z ≤ x + E*beta T) :
    -α⁻¹*x + decay D c η * |z/w|^(1+η) ≤ D*(c/2+E) := by
  have hc := hg.factor
  have he := hg.exponent
  have hp : 0 < 1+η := by positivity
  have hb := beta_pos T
  have hv := spatialWidth_pos ht
  have h₄ : |z/w|/D ≤ |z|/spatialWidth T := by
    rw [abs_div,abs_of_pos hw,div_div,mul_comm w]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hv h₁
  have h₅ := rpow_le_rpow (by positivity) h₄ hp.le
  rw [Real.div_rpow (abs_nonneg _) hD.le] at h₅
  have hl : decay D c η * |z/w|^(1+η) * α ≤
      c * (|z|/spatialWidth T)^(1+η) * beta T / 2 := by
    calc
      _ ≤ decay D c η * |z/w|^(1+η) * (D*beta T) :=
        mul_le_mul_of_nonneg_left h₂ (mul_nonneg (hg.decay_pos hD).le (by positivity))
      _ = c * (|z/w|^(1+η)/D^(1+η)) * beta T / 2 := by
        unfold decay
        field_simp
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_right _ ha
  rw [add_mul,neg_mul,neg_mul,mul_assoc,mul_comm x,inv_mul_cancel_left₀ ha.ne']
  linarith only [hl,hg.cost ht hz,hh,mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ c/2+E by positivity)]

end Free

end
end KPZ.Geodesics
