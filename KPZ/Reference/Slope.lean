module

public import KPZ.Reference.Rains

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Set

def tangent (m j x : ℝ) := (m-j)/x + j/(1-x) - 2*m

def potential (m j x : ℝ) := (m-j)*log x - j*log (1-x) - 2*m*x

theorem potential_deriv (m j : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (potential m j) (tangent m j x) x := by
  have h := ((((hasDerivAt_id' x).log hx.1.ne').const_mul (m-j)).sub
    ((((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx.2).ne').const_mul j)).sub
      ((hasDerivAt_id' x).const_mul (2*m))
  convert h using 1
  · rfl
  unfold tangent
  ring

theorem tangent_bound {m j a b x K : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K)
    (ha : 0 < a) (hb : b < 1) (hx : x ∈ Ioo a b)
    (h₁ : tangent m j a ≤ K) (h₂ : tangent m j b ≤ K) :
    tangent m j x ≤ K := by
  let q (u : ℝ) := (m-j)*(1-u)+j*u-(2*m+K)*(u*(1-u))
  have he (u : ℝ) (hu : 0 < u) (hu' : u < 1) : tangent m j u ≤ K ↔ q u ≤ 0 := by
    unfold tangent q
    have h := sub_pos.mpr hu'
    field_simp
    constructor <;> intro h <;> linarith only [h]
  have hab := hx.1.trans hx.2
  rw [he a ha (hab.trans hb)] at h₁
  rw [he b (ha.trans hab) hb] at h₂
  rw [he x (ha.trans hx.1) (hx.2.trans hb)]
  have hc : q x*(b-a) = q a*(b-x)+q b*(x-a)-(2*m+K)*(b-x)*(x-a)*(b-a) := by unfold q; ring
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hab)
  rw [zero_mul,hc]
  have hbx := sub_pos.mpr hx.2
  have hxa := sub_pos.mpr hx.1
  have hba := sub_pos.mpr hab
  exact sub_nonpos.mpr ((add_nonpos (mul_nonpos_of_nonpos_of_nonneg h₁ hbx.le)
    (mul_nonpos_of_nonpos_of_nonneg h₂ hxa.le)).trans (by positivity))

theorem cost_log (a b : Rate) (m : ℕ) {j : ℤ} (hj : 0 ≤ j) :
    log (rainsFactor a b m j) - (b.val-a.val)*(2*m) =
      potential m j b.val - potential m j a.val := by
  have ha := a.property.1
  have hb := b.property.1
  have ha' := sub_pos.mpr a.property.2
  have hb' := sub_pos.mpr b.property.2
  unfold rainsFactor factor potential
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul (by positivity)
    (by positivity),log_div ha'.ne' hb'.ne',log_div ha.ne' hb.ne',log_div hb.ne' ha.ne',
    show (j.toNat:ℝ) = j by exact_mod_cast (Int.toNat_of_nonneg hj)]
  ring

theorem cost_bound {a b : Rate} {m : ℕ} {j : ℤ} {K : ℝ} (hj : 0 ≤ j)
    (hK : 0 ≤ K) (hab : a.val < b.val)
    (h₁ : tangent m j a.val ≤ K) (h₂ : tangent m j b.val ≤ K) :
    log (rainsFactor a b m j) - (b.val-a.val)*(2*m) ≤ (b.val-a.val)*K := by
  have hd : ∀ x ∈ Icc a.val b.val, HasDerivAt (potential m j) (tangent m j x) x :=
    fun _ hx => potential_deriv _ _ ⟨a.property.1.trans_le hx.1,hx.2.trans_lt b.property.2⟩
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ hab
    (fun _ hu => (hd _ hu).continuousAt.continuousWithinAt)
    (fun _ hu => hd _ (Ioo_subset_Icc_self hu))
  have h := tangent_bound (by positivity) hK a.property.1 b.property.2 hx h₁ h₂
  rw [he,div_le_iff₀ (sub_pos.mpr hab),mul_comm K] at h
  rwa [cost_log _ _ _ hj]

end
end KPZ.Reference
