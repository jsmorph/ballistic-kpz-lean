module

public import KPZ.Approach.Tangent
public import KPZ.Approach.Centers

@[expose] public section

namespace KPZ

open MeasureTheory Filter Real
open scoped NNReal ENNReal
noncomputable section

variable {b m R η : ℝ}

namespace Approach

theorem failure_bound {q : ℝ} {D : ℕ} (hq : q < 1) (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ s : ℕ in atTop, ∀ (j a : ℕ) (x : ℤ) (τ : ℝ≥0),
      (s:ℝ) ≤ a*τ → a*(τ:ℝ) ≤ D*((j+1:ℝ)*s) →
      (∀ y ∈ band x (R*s), |(y:ℝ)| ≤ q*(a*(τ:ℝ)) ∧
        (profile b-m*b)*(a*(τ:ℝ)) + m*y - η*((j+1:ℝ)*s)/2 ≤ scoreShape y (a*(τ:ℝ))) →
      (clocks (a*τ)).real (approachFailure b m R η s j a x τ) ≤ 6/(s:ℝ)^6 := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have he := ht.eventually (shapeError_eventually (scoreFactor q 6 + 2)
    (show 0 < η/(2*D) by positivity))
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((interior_eventually hq
    (show (0:ℝ) < 6 by norm_num)).and he)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T:ℝ)),
    eventually_gt_atTop 0] with s hs hs' j a x τ hlow hhigh hsite
  have ha : T ≤ a*τ := by
    rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_natCast]
    exact hs.trans hlow
  obtain ⟨hi,he⟩ := hT (a*τ) ha
  simp only [id_eq,NNReal.coe_mul,NNReal.coe_natCast] at hi he
  have herror : (scoreFactor q 6 + 2) * shapeError (a*(τ:ℝ)) ≤ η*((j+1:ℝ)*s)/2 := by
    apply he.trans
    apply (mul_le_mul_of_nonneg_left hhigh (by positivity : 0 ≤ η/(2*D))).trans
    exact le_of_eq (by field_simp)
  apply le_trans _ (hi.trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    rintro ω ⟨y,hy,hn⟩
    obtain ⟨hy₁,hy₂⟩ := hsite y hy
    refine ⟨y,hy₁,?_⟩
    rintro ⟨k,hk,he⟩
    exact hn ⟨k,hk,by linarith [(abs_le.mp he).1]⟩
  · rw [rpow_neg (by positivity), show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,
      rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hlow _)

end Approach

open Approach

theorem approach (hb : |b| < 1) (hm : m = slopePlus b ∨ m = slopeMinus b)
    (hR : 0 < R) (hη : 0 < η) : HasApproach b m R η := by
  obtain ⟨σ,q,D,hσ,hq,hD,hsite⟩ := tangent hb hm (show 0 < 5*R+6 by positivity) hη
  have hD' : 0 < D := by omega
  refine ⟨D,hD',?_⟩
  filter_upwards [failure_bound (R := R) (b := b) (m := m) hq hD' hη,
    eventually_ge_atTop 1] with s hf hs τ hτ ht
  let a (j : ℕ) := b*τ*(D*s*(j+1) : ℕ)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  refine ⟨fun j => center σ R (a j) s j,center_pairwise hσ hR hs' a,?_⟩
  intro j
  let u := (j+1:ℝ)*s
  let t := ((D*s*(j+1):ℕ):ℝ)*τ
  have hu : 0 < u := by unfold u; positivity
  have ht₀ : t = D*u*τ := by unfold t u; push_cast; ring
  have ht₁ : D*u ≤ 2*t := by
    rw [ht₀]
    linarith [mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ D*u)]
  have ht₂ : t ≤ D*u := by
    rw [ht₀]
    exact mul_le_of_le_one_right (by positivity) (NNReal.coe_le_coe.mpr ht)
  have ht₃ : (s:ℝ) ≤ t := by
    have hu' : (s:ℝ) ≤ u := le_mul_of_one_le_left (by positivity) (by simp)
    have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
    nlinarith
  refine hf j _ _ τ ht₃ ht₂ ?_
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := center_side hσ hR hs' hy
  rw [show a j = b*t by unfold a t; ring] at hy₁ hy₂
  exact hsite y t u hu ht₁ hy₁ hy₂

end
end KPZ
