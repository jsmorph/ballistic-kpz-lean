module

public import KPZ.BoxBounds.Maximum

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields PressureBlocks Barrier
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r a b A R u : ℝ} {x y : ℤ}

variable {η δ D C w z z' : ℝ}

private theorem narrow (A : ℝ) (hR : 1 ≤ R) :
    ∀ᶠ r : ℝ in atTop, ∀ a, Scale A r a → 2*R * width (a/r) ≤ 1 := by
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_nhdsWithin_iff.mp
    (width_tendsto (fun _ => angular_contraction.loss_pos))).1 (1/(2*R)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).eventually_gt_atTop (A/δ)]
    with r hr ht a ha
  have hv := div_pos ha.pos hr
  have hx : dist (a/r) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hv,div_lt_iff₀ hr]
    rw [← sqrt_eq_rpow,div_lt_iff₀' hδ] at ht
    apply ha.upper.trans_lt
    apply (mul_lt_mul_of_pos_right ht (sqrt_pos.mpr hr)).trans_eq
    rw [mul_assoc,mul_self_sqrt hr.le]
  have hh := hd (Set.mem_Ioi.mpr hv) hx
  rw [Real.dist_eq,sub_zero,abs_of_pos (KPZ.width_pos hv),lt_div_iff₀' (by positivity)] at hh
  exact hh.le

private theorem negligible (A C : ℝ) (hC : 0 < C) :
    ∀ᶠ r : ℝ in atTop, ∀ a, Scale A r a → C*a < r^(3/4:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_gt_atTop (C*A)]
    with r hr ht a ha
  apply (mul_le_mul_of_nonneg_left ha.upper hC.le).trans_lt
  rw [← mul_assoc,sqrt_eq_rpow]
  apply (mul_lt_mul_of_pos_right ht (by positivity : 0 < r^(1/2:ℝ))).trans_eq
  rw [← rpow_add hr]
  norm_num

theorem shape_window (A : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a, Scale A n a →
      ∀ z, |z| ≤ R * width (a/n) → |z| ≤ 1/2 ∧ (n:ℝ) * loss z ≤ C*a ∧
        (n:ℝ) * loss z < (n:ℝ)^(3/4:ℝ) := by
  obtain ⟨k,_,hk⟩ := Centered.window_tail.upper_power
  let C := (2*R)^k
  have hC : 0 < C := pow_pos (by linarith) _
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((narrow A hR).and (negligible A C hC))] with n hs a ha z hz
  have hn := zero_lt_one.trans_le ha.base
  have hp := div_pos ha.pos hn
  have h := hs.1 a ha
  have hl : (n:ℝ) * loss z ≤ C*a := by
    have hh : loss z ≤ C * (a/n) := (hk (KPZ.width_pos hp) hR h hz).trans
      (mul_le_mul_of_nonneg_left (loss_width_le hp.le) hC.le)
    apply (mul_le_mul_of_nonneg_left hh hn.le).trans_eq
    rw [mul_left_comm,mul_div_cancel₀ _ hn.ne']
  exact ⟨by linarith,hl,hl.trans_lt (hs.2 a ha)⟩

theorem loss_change (hw : 0 < w) (hz : |z| ≤ D*w)
    (hh : ∀ y, |y| ≤ (D+1)*w → |y| ≤ 1/2 ∧ r * loss y ≤ C*a ∧ r * loss y < r^(3/4:ℝ))
    (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |z'-z| ≤ δ*w) :
    r * loss z' ≤ r * loss z + δ * (C*a) := by
  let v := z+(z'-z)/δ
  have hv : |v| ≤ (D+1)*w := by
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos hδ]
    have ht := (div_le_iff₀' hδ).mpr he
    linarith
  obtain ⟨h₁,h₂,_⟩ := hh v hv
  have h₃ := (hh z (by linarith)).1
  have hz' : |z| ≤ 1 := by linarith
  have h₄ := loss_convex.2 (show z ∈ Set.Icc (-1) 1 by exact abs_le.mp hz')
    (show v ∈ Set.Icc (-1) 1 by exact abs_le.mp (by linarith))
    (sub_nonneg.mpr hδ') hδ.le (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h₄
  have ht : (1-δ)*z + δ*v = z' := by
    unfold v
    rw [mul_add δ,mul_div_cancel₀ _ hδ.ne']
    ring
  rw [ht] at h₄
  linarith only [mul_le_mul_of_nonneg_left h₄ hr.le,mul_le_mul_of_nonneg_left h₂ hδ.le,
    mul_nonneg (mul_pos hr hδ).le (loss_nonneg hz')]

end

end KPZ.BoxBounds
