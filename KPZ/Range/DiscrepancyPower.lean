module

public import KPZ.Centered.Theorem

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Centered
variable {s : ℝ≥0} {A r ξ q p η ε δ R V U C u a b d D z : ℝ} {ω : Slice} {k n : ℕ}

theorem sublinear_envelope (hD : 0 < D) (ha : 0 < a) (ha' : a < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → D*W^a ≤ ε*W+C := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((rpow_sublinear ha' (div_pos hε hD)).and (eventually_ge_atTop 1))
  have hT' := NNReal.coe_pos.mpr (zero_lt_one.trans_le (hT T le_rfl).2)
  refine ⟨D*(T:ℝ)^a,by positivity,?_⟩
  intro W hW
  have hw := zero_le_one.trans hW
  rcases le_total W (T:ℝ) with h|h
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hw h ha.le) hD.le)
  have he := (hT W.toNNReal (by rwa [← NNReal.coe_le_coe,coe_toNNReal _ hw])).1
  rw [coe_toNNReal _ hw] at he
  refine le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left he hD.le).trans_eq ?_) (by positivity)
  rw [← mul_assoc,mul_div_cancel₀ _ hD.ne']

def adjust (r u D : ℝ) := u+(r+2)*log D

theorem adjusted_bound (hr : 1 ≤ r) (hη : 0 < η) (hD : 1 ≤ D) (hD' : D ≤ 3*R)
    (hR : 1 ≤ R) (hu : 1 ≤ u) :
    adjust r u D ≤ (1+(r+2)*3^η/η)*(R+u^η⁻¹)^η := by
  let W := R+u^η⁻¹
  have hR₀ := zero_lt_one.trans_le hR
  have hu₀ := zero_lt_one.trans_le hu
  have hW : 0 < W := by unfold W; positivity
  have h₀ : u ≤ W^η := by
    have he : u^η⁻¹ ≤ W := le_add_of_nonneg_left hR₀.le
    have ht := rpow_le_rpow (by positivity) he hη.le
    rwa [← rpow_mul hu₀.le,inv_mul_cancel₀ hη.ne',rpow_one] at ht
  have h₁ : D ≤ 3*W := hD'.trans (by unfold W; gcongr; exact le_add_of_nonneg_right (by positivity))
  have h₂ := (log_le_rpow_div (zero_le_one.trans hD) hη).trans
    (div_le_div_of_nonneg_right (rpow_le_rpow (zero_le_one.trans hD) h₁ hη.le) hη.le)
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3) hW.le] at h₂
  unfold adjust
  exact (add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ (by linarith))).trans_eq (by unfold W; ring)

theorem discrepancy_power (hA : 1 ≤ A) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    ∃ p : ℝ, 1 ≤ p ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ R u D : ℝ, 1 ≤ R → 1 ≤ u → 1 ≤ D → D ≤ 3*R →
        (A*(adjust r u D)^q*(1+R)^ξ)^2 ≤ ε*(R+u^p)+C := by
  let η := (1/2-ξ)/(2*q)
  have hq' := zero_lt_one.trans_le hq
  have hη : 0 < η := div_pos (sub_pos.mpr hξ') (by positivity)
  have hη' : η ≤ 1 := (div_le_one (by positivity : 0 < 2*q)).mpr (by linarith)
  let m := (η*q+ξ)*2
  have hm : 0 < m := by unfold m; positivity
  have hm' : m < 1 := by
    have he : η * (2*q) = 1/2-ξ := div_mul_cancel₀ _ (by positivity)
    unfold m
    linarith only [he,hξ']
  let K := 1+(r+2)*3^η/η
  have hK : 0 < K := by unfold K; positivity
  refine ⟨η⁻¹,one_le_inv₀ hη |>.mpr hη',?_⟩
  intro ε hε
  obtain ⟨C,hC,h⟩ := sublinear_envelope (D := (A*K^q*2^ξ)^2) (by positivity) hm hm' hε
  refine ⟨C,hC,?_⟩
  intro R u D hR hu hD hD'
  let W := R+u^η⁻¹
  have hu' := zero_lt_one.trans_le hu
  have hD₀ := zero_lt_one.trans_le hD
  have hW : 1 ≤ W := hR.trans (le_add_of_nonneg_right (by positivity))
  have hW' := zero_lt_one.trans_le hW
  have ht : 0 ≤ adjust r u D := by have := log_nonneg hD; unfold adjust; positivity
  have h₀ : adjust r u D ≤ K*W^η := adjusted_bound hr hη hD hD' hR hu
  have h₁ : 1+R ≤ 2*W := by unfold W; linarith only [hR,show 0 ≤ u^η⁻¹ by positivity]
  refine le_trans ?_ (h W hW)
  calc
    _ ≤ (A*(K*W^η)^q*(2*W)^ξ)^2 := by gcongr
    _ = (A*K^q*2^ξ)^2*W^m := by
      unfold m
      rw [mul_rpow hK.le (by positivity),← rpow_mul hW'.le,
        mul_rpow (by norm_num : (0:ℝ) ≤ 2) hW'.le,rpow_mul hW'.le (η*q+ξ) 2,
        rpow_two,rpow_add hW']
      ring

end
end KPZ.Range
