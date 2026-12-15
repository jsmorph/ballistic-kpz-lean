module

public import KPZ.Comparison.Endpoint.Perturb

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {h v S T' : ℝ≥0} {a' R L : ℝ} {x' : ℤ} {ρ : Timeline}

theorem choose_gap (S : ℝ≥0) (hδ : 0 < δ) :
    ∃ L q : ℝ, 1 ≤ L ∧ 0 < q ∧ ∀ r : ℝ, 1 ≤ r → ∀ h : ℝ≥0, 1 ≤ h →
      ∃ t : ℝ≥0, 2*h ≤ t ∧ (t:ℝ) = L*r^q*h ∧
        ∀ v : ℝ≥0, t ≤ 2*v → S ≤ v ∧ r ≤ (v:ℝ)^δ := by
  refine ⟨2*((S:ℝ)+1),1/δ,by linarith [S.coe_nonneg],by positivity,?_⟩
  intro r hr h hh
  have hr₀ := zero_lt_one.trans_le hr
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hk : 1 ≤ r^(1/δ) := one_le_rpow hr (by positivity)
  have hs : 1 ≤ (S:ℝ)+1 := by simp
  let t : ℝ≥0 := ⟨2*((S:ℝ)+1)*r^(1/δ)*h,by positivity⟩
  have ht : (t:ℝ) = 2*((S:ℝ)+1)*r^(1/δ)*h := rfl
  refine ⟨t,?_,ht,?_⟩
  · rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat,ht]
    apply mul_le_mul_of_nonneg_right _ h.coe_nonneg
    linarith only [one_le_mul_of_one_le_of_one_le hs hk]
  intro v hv
  rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat,ht] at hv
  have h₁ : ((S:ℝ)+1)*r^(1/δ) ≤ v := by
    linarith only [hv,le_mul_of_one_le_right (by positivity : 0 ≤ ((S:ℝ)+1)*r^(1/δ)) hh']
  have h₂ := (le_mul_of_one_le_left (by positivity : 0 ≤ r^(1/δ)) hs).trans h₁
  have h₃ := (le_mul_of_one_le_right (by positivity : 0 ≤ (S:ℝ)+1) hk).trans h₁
  refine ⟨NNReal.coe_le_coe.mp (by linarith),?_⟩
  have he := rpow_le_rpow (by positivity) h₂ hδ.le
  rwa [← rpow_mul hr₀.le,one_div_mul_cancel hδ.ne',rpow_one] at he

theorem end_gap (he : a+T = a'+T') (hd : |(T:ℝ)-T'| ≤ h)
    (ht : 2*h ≤ t) (ht' : t ≤ T) :
    ∃ v : ℝ≥0, h ≤ v ∧ t ≤ 2*v ∧ v ≤ 2*t ∧ a+t = a'+v ∧ T' = v+(T-t) := by
  have hh := abs_le.mp hd
  have ht₀ : 2*(h:ℝ) ≤ t := by exact_mod_cast ht
  let v : ℝ≥0 := ⟨t+(T':ℝ)-T,by linarith [h.coe_nonneg]⟩
  refine ⟨v,?_,?_,?_,?_,?_⟩
  all_goals have hv : (v:ℝ) = t+(T':ℝ)-T := rfl
  · exact NNReal.coe_le_coe.mp (by linarith)
  · rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat]; linarith
  · rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat]; linarith
  · linarith
  · rw [← NNReal.coe_inj,NNReal.coe_add,NNReal.coe_sub ht']; linarith

theorem shorter_beta (hh : 0 < h) (ht : 0 < t) (hv : 0 < v) (ht' : 2*h ≤ t)
    (he : (t : ℝ) = L*r^q*h) (hv' : v ≤ 2*t) :
    beta v ≤ 2*L*r^q*beta h := by
  have h₁ : h ≤ t := le_trans (by simp [two_mul]) ht'
  have h₂ := beta_div_antitone hh h₁
  rw [div_le_div_iff₀ (NNReal.coe_pos.mpr ht) (NNReal.coe_pos.mpr hh),he] at h₂
  have h₃ : beta t ≤ L*r^q*beta h := by
    apply le_of_mul_le_mul_right _ (NNReal.coe_pos.mpr hh)
    linarith only [h₂]
  have h₄ := (beta_mono hv hv').trans (beta_scale_upper ht (by norm_num : 1 ≤ (2:ℝ≥0)))
  rw [NNReal.coe_ofNat] at h₄
  linarith only [h₃,h₄]

end
end KPZ.Comparison.Endpoint
