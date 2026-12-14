module

public import KPZ.Rescaling
public import KPZ.Scale

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

def intrinsic (A : ℝ≥0 → ℝ) (t : ℝ≥0) := cubeScale 3 * A t

theorem intrinsic_factor {A : ℝ≥0 → ℝ} {P : ℝ} (hP : 0 < P)
    (hA : ∀ t, 1 ≤ t → 0 < A t)
    (h : Tendsto (fun t => A t ^ 3 / (t : ℝ)) atTop (𝓝 P)) :
    ∃ a : ℝ, 0 < a ∧ a^3 = 3 * P ∧
      Tendsto (fun t => intrinsic A t / cubeScale t) atTop (𝓝 a) := by
  let a := (3*P) ^ ((3 : ℕ) : ℝ)⁻¹
  have hc : a^3 = 3*P :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide)
  refine ⟨a,Real.rpow_pos_of_pos (by positivity) _,hc,?_⟩
  have hl := (h.const_mul 3).rpow_const
    (p := ((3 : ℕ) : ℝ)⁻¹) (Or.inl (by positivity))
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hs : 0 < intrinsic A t / cubeScale t :=
    div_pos (mul_pos (cubeScale_pos (by norm_num)) (hA t ht))
      (cubeScale_pos (zero_lt_one.trans_le ht))
  have he : 3 * (A t ^ 3 / (t : ℝ)) = (intrinsic A t / cubeScale t)^3 := by
    rw [div_pow,intrinsic,mul_pow,cubeScale_cube,cubeScale_cube,mul_div_assoc]
    norm_num
  rw [he, Real.pow_rpow_inv_natCast hs.le (by decide : 3 ≠ 0)]

theorem fixed_coefficient (A : ℝ≥0 → ℝ) (d : ℕ → ℝ) (ν : ProbabilityMeasure ℝ) {V C δ : ℝ}
    (hV : 0 < V) (hC : 0 < C) (hδ : 0 < δ)
    (hA : ∀ t, 1 ≤ t → 0 < A t) (hm : MonotoneOn A (Set.Ici 1))
    (hreg : ∀ u : ℝ≥0, 0 < u →
      Tendsto (fun t => A (u*t) / A t) atTop (𝓝 (cubeScale u)))
    (ha : Tendsto (fun n : ℕ => d n / A n ^ 3) atTop (𝓝 (24 / V^2)))
    (hd : ∀ᶠ n : ℕ in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * A n ^ 3)
    (hlaw : FlatLimit (intrinsic A) 1 ν) :
    ∃ κ a : ℝ, 0 < κ ∧ 0 < a ∧ a^3 = κ * V^2 / 8 ∧
      Tendsto (fun n : ℕ => d n / (n : ℝ)) atTop (𝓝 κ) ∧ FlatLimit cubeScale a ν := by
  obtain ⟨κ,hκ,hk,h⟩ := scale_limit A d hV hC hδ hA hm hreg ha hd
  obtain ⟨a,hap,he,ht⟩ := intrinsic_factor (by positivity) hA h
  refine ⟨κ,a,hκ,hap,he.trans (by ring),hk,?_⟩
  have hn : ∀ᶠ t in atTop, intrinsic A t ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact (mul_pos (cubeScale_pos (by norm_num : (0 : ℝ≥0) < 3)) (hA t ht)).ne'
  simpa using hlaw.rescale hn ht

theorem flat_law_of_intrinsic (A : ℝ≥0 → ℝ) (d : ℕ → ℝ) (ν : ProbabilityMeasure ℝ) {V C δ : ℝ}
    (hν : IsTracyWidomGOE ν) (hv : 0 < lawVariance ν)
    (hV : 0 < V) (hC : 0 < C) (hδ : 0 < δ)
    (hA : ∀ t, 1 ≤ t → 0 < A t) (hm : MonotoneOn A (Set.Ici 1))
    (hreg : ∀ u : ℝ≥0, 0 < u →
      Tendsto (fun t => A (u*t) / A t) atTop (𝓝 (cubeScale u)))
    (ha : Tendsto (fun n : ℕ => d n / A n ^ 3) atTop (𝓝 (24 / V^2)))
    (hd : ∀ᶠ n : ℕ in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * A n ^ 3)
    (hlaw : FlatLimit (intrinsic A) 1 ν) : FlatOnePointLaw := by
  obtain ⟨_,a,_,hp,_,_,h⟩ := fixed_coefficient A d ν hV hC hδ hA hm hreg ha hd hlaw
  exact ⟨speed_pos,a,ν,hp,hν,hv,h⟩

end
end KPZ
