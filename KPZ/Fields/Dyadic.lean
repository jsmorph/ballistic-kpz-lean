module

public import KPZ.Fields.Near

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

def dyadic (t : ℝ≥0) (n : ℕ) := 2^n * t

@[simp] theorem dyadic_zero (t : ℝ≥0) : dyadic t 0 = t := by simp [dyadic]

theorem dyadic_succ (t : ℝ≥0) (n : ℕ) :
    dyadic t (n+1) = dyadic t n + dyadic t n := by
  unfold dyadic
  rw [pow_succ',mul_assoc,two_mul]

theorem dyadic_real (t : ℝ≥0) (n : ℕ) : (dyadic t n : ℝ) = 2^n * (t : ℝ) := by
  simp [dyadic]

theorem le_dyadic (t : ℝ≥0) (n : ℕ) : t ≤ dyadic t n :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

theorem dyadic_tendsto {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (dyadic t) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ≥0) < 2)).atTop_mul_const ht

theorem along_dyadics {P : ℝ≥0 → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ t in atTop, ∀ n, P (dyadic t n) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop T] with t ht n
  exact hT _ (ht.trans (le_dyadic t n))

private theorem dyadic_turn (h : AngularContraction) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ≥0 in atTop,
      2 * angularWidth (dyadic t k) ≤ angularWidth t := by
  obtain ⟨K,hK,hh⟩ := h
  have hp := zero_lt_one.trans_le hK
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ≥0) < 2)
  refine ⟨k,Nat.pos_of_ne_zero fun he => by rw [he,pow_zero] at hk; exact hk.not_ge hK,?_⟩
  have hl : Tendsto (fun t => dyadic t k) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [hl.eventually hh,eventually_gt_atTop 0] with t ht ht'
  have hm : t ≤ dyadic t k / K := (le_div_iff₀ hp).mpr
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hk.le ht'.le)
  have hs := angularWidth_antitone ht' hm
  linarith [angularWidth_pos (ht'.trans_le (le_dyadic t k))]

theorem AngularContraction.geometric (h : AngularContraction) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ n : ℕ,
      angularWidth (dyadic t n) ≤ 2 * r^n * angularWidth t ∧
      beta (dyadic t n) / (dyadic t n : ℝ) ≤ 2 * r^n * (beta t / (t : ℝ)) := by
  obtain ⟨k,hk,hh⟩ := dyadic_turn h
  let r := (1/2 : ℝ)^(1/(k : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have he : r^k = 1/2 := by
    rw [show r = (1/2 : ℝ)^(1/(k : ℝ)) from rfl,← rpow_mul_natCast (by norm_num),
      div_mul_cancel₀ _ hk',rpow_one]
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [along_dyadics hh,eventually_gt_atTop 0] with t h ht
  have hw (n : ℕ) : angularWidth (dyadic t n) ≤ 2 * r^n * angularWidth t := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases le_or_gt k n with hn|hn
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
        have hl := ih j (by omega)
        have h₁ := h j
        rw [show dyadic (dyadic t j) k = dyadic t (k+j) by
          unfold dyadic; rw [pow_add,mul_assoc]] at h₁
        rw [pow_add,he]
        linarith
      · have hl := pow_le_pow_of_le_one hr.le hr'.le hn.le
        rw [he] at hl
        apply (angularWidth_antitone ht (le_dyadic _ _)).trans
        exact le_mul_of_one_le_left (angularWidth_pos ht).le (by linarith)
  intro n
  refine ⟨hw n,?_⟩
  have h₁ := (spatialWidth_ratio ht (le_dyadic t n)).2
  have ht' := ht.trans_le (le_dyadic t n)
  have h₂ := (div_le_div_iff₀ (spatialWidth_pos ht') (beta_pos _)).mp h₁
  unfold spatialWidth at h₂
  have h₃ := mul_le_mul_of_nonneg_left (hw n)
    (show 0 ≤ beta t * (dyadic t n : ℝ) from mul_nonneg (beta_pos _).le (NNReal.coe_nonneg _))
  rw [← mul_div_assoc,div_le_div_iff₀ (NNReal.coe_pos.mpr ht') (NNReal.coe_pos.mpr ht)]
  apply le_of_mul_le_mul_right _ (angularWidth_pos ht)
  linarith only [h₂,h₃]

end
end KPZ.Fields
