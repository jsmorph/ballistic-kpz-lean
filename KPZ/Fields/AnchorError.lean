module

public import KPZ.Fields.Bridge

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {s t : ℝ≥0} {u ε C p η : ℝ}

def anchor (s : ℝ≥0) (j : ℤ) : ℤ := j * cellSize s

theorem anchor_abs (s : ℝ≥0) (j : ℤ) :
    |(anchor s j : ℝ)| = |(j : ℝ)| * cellSize s := by
  simp [anchor,abs_mul]

theorem anchor_above (hs : 0 < s) (hst : 4*s ≤ t) (z : ℤ) (hz : |(z : ℝ)| ≤ t/4) :
    ∃ j ∈ startCells t 2, z ≤ anchor s j ∧ |(anchor s j : ℝ)-z| ≤ spatialWidth s ∧
      |(anchor s j : ℝ)| ≤ t/2 := by
  let j : ℤ := -(-z / cellSize s)
  have h : anchor s j - z ∈ cell (cellSize s) 0 := by
    have h := mem_cell (cellSize_pos hs) (-z)
    simp only [cell,Finset.mem_Ico,anchor,j,neg_mul,zero_mul,zero_add] at h ⊢
    omega
  have h₁ := cellSize_mem h
  rw [Int.cast_sub] at h₁
  have h₂ : 4*(s : ℝ) ≤ t := by exact_mod_cast hst
  have h₃ := spatialWidth_le s
  have ha : |(anchor s j : ℝ)| ≤ t/2 := by
    rw [abs_le] at hz ⊢
    constructor <;> linarith
  refine ⟨j,?_,by exact_mod_cast sub_nonneg.mp h₁.1,
    by rw [abs_of_nonneg h₁.1]; exact h₁.2.le,ha⟩
  rw [startCells,mem_window,sub_zero]
  apply Nat.le_floor
  rw [cast_abs_int]
  rw [anchor_abs] at ha
  have hm : 1 ≤ (cellSize s : ℝ) := by exact_mod_cast cellSize_pos hs
  linarith only [ha,le_mul_of_one_le_right (abs_nonneg (j : ℝ)) hm,t.coe_nonneg]

private theorem anchor_index :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ s : ℝ≥0, 0 < s → s ≤ t → ∀ j : ℤ,
      |(anchor s j : ℝ)| ≤ t/2 →
      1 + |(j : ℝ)| ≤ (t : ℝ)/s * (2+B t (anchor s j)/beta t) := by
  filter_upwards [mean_linear (by norm_num : (1/2 : ℝ) < 1)]
    with t ht s hs hst j hj
  have h₁ : |(anchor s j : ℝ)| / spatialWidth t ≤ 1 + B t (anchor s j)/beta t := by
    linarith only [ht _ (by linarith : |(anchor s j : ℝ)| ≤ 1/2*(t : ℝ))]
  have hm := (spatialWidth_ratio hs hst).1
  have hs' := NNReal.coe_pos.mpr hs
  have ht' := NNReal.coe_pos.mpr (hs.trans_le hst)
  have h₂ : |(j : ℝ)| * (s/t : ℝ) ≤ |(anchor s j : ℝ)| / spatialWidth t := by
    apply (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans
    rw [← mul_div_assoc,anchor_abs]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (abs_nonneg _))
      (spatialWidth_pos (hs.trans_le hst)).le
  have hi := mul_le_mul_of_nonneg_left (h₂.trans h₁) (div_pos ht' hs').le
  rw [← mul_assoc,mul_right_comm,div_mul_div_cancel₀ hs'.ne',div_self ht'.ne',one_mul] at hi
  linarith only [hi,(one_le_div hs').mpr (NNReal.coe_le_coe.mpr hst)]

private theorem weighted_log (hp : 0 < p) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ G R u v : ℝ, 1 ≤ G → 1 ≤ R → 1 ≤ u → 1 ≤ v → v ≤ G*R →
      (u+2*log v)^p ≤ R * (D * G^η * u^p) := by
  let M := 1 + 1/η
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨D,hD,hl⟩ := log_power_absorb (rpow_pos_of_pos hM p) hp zero_lt_one
  refine ⟨1+D,by positivity,?_⟩
  intro G R u v hG hR hu hv hv'
  have hpG := zero_lt_one.trans_le hG
  have hpR := zero_lt_one.trans_le hR
  have h₁ := one_le_rpow hG hη.le
  have h₂ := log_le_log (zero_lt_one.trans_le hv) hv'
  rw [log_mul hpG.ne' hpR.ne'] at h₂
  have h₃ : u+2*log v ≤ M*(u+2*log (G^η*R)) := by
    rw [log_mul (by positivity) hpR.ne',log_rpow hpG]
    have h₄ : u + 2*log G + 2*log R ≤ M*(u+2*(η*log G+log R)) := by
      unfold M
      field_simp
      linarith only [hu,log_nonneg hR,mul_nonneg (sq_nonneg η) (log_nonneg hG)]
    linarith only [h₂,h₄]
  have h₄ := one_le_mul_of_one_le_of_one_le h₁ hR
  have hu' := zero_lt_one.trans_le hu
  apply (rpow_le_rpow (by have := log_nonneg hv; positivity) h₃ hp.le).trans
  rw [mul_rpow hM.le (by have := log_nonneg h₄; positivity)]
  apply (hl _ _ h₄ hu).trans
  have h₅ := le_mul_of_one_le_left (show 0 ≤ D*u^p by positivity) h₄
  have h₆ := le_mul_of_one_le_right (zero_le_one.trans h₄) (one_le_rpow hu hp.le)
  linarith only [h₅,h₆]

theorem anchor_error (hC : 0 < C) (hp : 0 < p) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ s : ℝ≥0, 0 < s → s ≤ t →
      ∀ j : ℤ, |(anchor s j : ℝ)| ≤ t/2 → ∀ u ε : ℝ, 1 ≤ u → 0 < ε → ε ≤ 1 →
      C * beta t * (cellParameter u j)^p / ε ≤
        ε * B t (anchor s j) + D * beta t * ((t : ℝ)/s)^η * u^(2*p)/ε^3 := by
  have hp' : 0 < 2*p := by positivity
  obtain ⟨D,hD,h⟩ := weighted_log hp' hη
  refine ⟨2+C^2*D,by positivity,?_⟩
  filter_upwards [anchor_index] with t hi s hs hst j hj u ε hu hε hε'
  have hu' := zero_lt_one.trans_le hu
  have hb := beta_pos t
  have hG := (one_le_div (NNReal.coe_pos.mpr hs)).mpr (NNReal.coe_le_coe.mpr hst)
  have hr : 1 ≤ 2+B t (anchor s j)/beta t := by
    linarith [div_nonneg (B_nonneg t (anchor s j)) hb.le]
  have h₁ := h _ _ u _ hG hr hu (le_add_of_nonneg_right (abs_nonneg _)) (hi _ hs hst j hj)
  have hz := one_le_rpow hG hη.le
  have hu₀ := one_le_rpow hu hp'.le
  have hG' := zero_lt_one.trans_le hG
  have h₀ := (hu'.trans_le (cellParameter_ge u j)).le
  change (cellParameter u j)^(2*p) ≤ _ at h₁
  rw [mul_comm (2 : ℝ) p,rpow_mul h₀,rpow_two] at h₁
  let Z := C^2 * D * beta t * ((t : ℝ)/s)^η * u^(2*p) / ε^2
  have h₂ : (C * beta t * (cellParameter u j)^p / ε)^2 ≤
      (B t (anchor s j) + 2*beta t)*Z := by
    rw [div_pow,mul_pow (C * beta t)]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      (sq_nonneg _)) (sq_nonneg _)).trans
    unfold Z
    apply le_of_eq
    field_simp
    ring
  apply (young_bound h₂ hε (by unfold Z; positivity)).trans
  rw [mul_add ε,add_assoc]
  apply add_le_add le_rfl
  have h₃ := (pow_le_one₀ hε.le hε' (n := 4)).trans
    (one_le_mul_of_one_le_of_one_le hz hu₀)
  unfold Z
  field_simp
  linarith only [h₃]

end
end KPZ.Fields
