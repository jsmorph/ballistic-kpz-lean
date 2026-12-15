module

public import KPZ.TimeDelay.Cone
public import KPZ.TimeDelay.Envelope

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Fields.Contact

variable {t : ℝ≥0} {α k K R E N : ℝ} {l : ℕ}

def Comparison (α k K : ℝ) :=
  ∀ D : ℝ, 0 < D → ∀ l : ℕ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℝ in atTop, ∀ᶠ t : ℝ≥0 in atTop,
      Except (clocks (l*t)) (1/N^10)
        (Between (l*(t:ℝ)) (D*N*realSpan α t) k K (C*log N^2*realScale α t))

theorem enlarge {R' E' : ℝ} {ω : Slice} (h : Between ((l*t:ℝ≥0):ℝ) R k K E ω)
    (hR : R' ≤ R) (hE : E ≤ E') : Between (l*(t:ℝ)) R' k K E' ω := by
  rw [NNReal.coe_mul,NNReal.coe_natCast] at h
  intro i hi j hj
  obtain ⟨h₁,h₂⟩ := h i (hi.trans hR) j (hj.trans hR)
  exact ⟨(sub_le_sub_left hE _).trans h₁,h₂.trans (add_le_add le_rfl hE)⟩

theorem dilate (hl : 1 ≤ l) :
    Tendsto (fun t : ℝ≥0 => l*t) atTop atTop :=
  tendsto_id.const_mul_atTop (by exact_mod_cast (zero_lt_one.trans_le hl))

theorem narrow (ha : 0 < α) (ha' : α < 1/2) (D : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t : ℝ≥0 in atTop, D*realSpan α t ≤ δ*t := by
  have h := (sublinear ha ha').2.const_mul D
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hd,eventually_gt_atTop 0] with t h ht
  rw [← mul_div_assoc,div_le_iff₀ (NNReal.coe_pos.mpr ht)] at h
  exact h

private theorem expand (t : ℝ≥0) (hl : 1 ≤ l) {p : ℝ} (hp : p ≤ 1) :
    (((l:ℝ≥0)*t:ℝ≥0):ℝ)^p ≤ l*(t:ℝ)^p := by
  rw [NNReal.coe_mul,NNReal.coe_natCast,mul_rpow (by positivity) t.coe_nonneg]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by exact_mod_cast hl) hp)
    (by positivity)

theorem comparison (ha : 0 < α) (ha' : α < 1/2) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ Comparison α k K := by
  rcases le_or_gt α (1/3) with hs|hs
  · obtain ⟨U,hU,hu⟩ := span_upper ha hs
    obtain ⟨B,hB,hb⟩ := lower_cube ha ha'
    obtain ⟨k,K,H,hk,hK,hH,h⟩ := compact
    refine ⟨k,K,hk,hK,?_⟩
    intro D hD l hl
    have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
    refine ⟨H*l*B,by positivity,?_⟩
    filter_upwards [h (D*U) (by positivity),eventually_gt_atTop 0] with N h hN
    filter_upwards [hu,hb,(dilate hl).eventually h] with t hw hc he
    apply he.imp
    intro ω hω
    apply enlarge hω
    · have hv : (t:ℝ) ≤ ((l*t:ℝ≥0):ℝ) := by
        rw [NNReal.coe_mul,NNReal.coe_natCast]
        exact le_mul_of_one_le_left t.coe_nonneg hl'
      calc
        _ ≤ D*N*(U*(((l*t:ℝ≥0):ℝ)^(2/3:ℝ))) := by
          apply mul_le_mul_of_nonneg_left (hw.trans ?_) (by positivity)
          gcongr
        _ = _ := by ring
    have hf : cubeScale (l*t) ≤ l*(B*realScale α t) :=
      (expand t hl (by norm_num : (1/3:ℝ) ≤ 1)).trans (mul_le_mul_of_nonneg_left hc (by positivity))
    exact (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ H*log N^2)).trans_eq (by ring)
  obtain ⟨k,K,ρ,hk,hK,hρ,h⟩ := cone
  refine ⟨k,K,hk,hK,?_⟩
  intro D hD l hl
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  refine ⟨2*l,by positivity,?_⟩
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop 0] with N hn hN
  filter_upwards [narrow ha ha' (D*N) hρ,eventually_ge_atTop 1,
    (dilate hl).eventually (h α (1/N^10) hs (by positivity))] with t hw ht he
  apply he.imp
  intro ω hω
  apply enlarge hω
  · rw [NNReal.coe_mul,NNReal.coe_natCast]
    exact hw.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left t.coe_nonneg hl') hρ.le)
  have hf := (expand t hl (show α ≤ 1 by linarith)).trans
    (mul_le_mul_of_nonneg_left (scale_lower ha ha' ht).1 (Nat.cast_nonneg l))
  have hh := le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg l)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (realScale_pos α t).le)) (one_le_pow₀ (n := 2) hn)
  exact hf.trans (hh.trans_eq (by ring))

end
end KPZ.TimeDelay
