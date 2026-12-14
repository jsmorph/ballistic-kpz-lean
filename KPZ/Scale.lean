module

public import KPZ.Doubling
public import KPZ.OnePoint

@[expose] public section

namespace KPZ

open Filter Topology Real
open scoped NNReal
noncomputable section

theorem continuous_time_ratio (F : ℝ≥0 → ℝ) (hF : MonotoneOn F (Set.Ici 1)) {c : ℝ}
    (h : Tendsto (fun n : ℕ => F n / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ≥0 => F t / t) atTop (𝓝 c) := by
  let n (t : ℝ≥0) := ⌊(t : ℝ)⌋₊
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp hcoe
  have hd : Tendsto (fun t : ℝ≥0 => (n t : ℝ) / t) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hcoe
  have hu : Tendsto (fun t : ℝ≥0 => ((n t + 1 : ℕ) : ℝ) / t) atTop (𝓝 1) := by
    simpa [add_div] using hd.add (hcoe.const_div_atTop 1)
  have aux (m : ℝ≥0 → ℕ) (hm : Tendsto m atTop atTop)
      (hr : Tendsto (fun t => (m t : ℝ) / t) atTop (𝓝 1)) :
      Tendsto (fun t => F (m t) / t) atTop (𝓝 c) := by
    have hh := (h.comp hm).mul hr
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with t ht
    simp only [Function.comp_apply]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]
  have h1 : ∀ᶠ t in atTop, (1 : ℝ≥0) ≤ n t :=
    (hn.eventually (eventually_ge_atTop 1)).mono fun t ht => by exact_mod_cast ht
  have hl (t : ℝ≥0) : (n t : ℝ≥0) ≤ t := by
    rw [← NNReal.coe_le_coe,NNReal.coe_natCast]; exact Nat.floor_le t.coe_nonneg
  have hh (t : ℝ≥0) : t ≤ ((n t+1 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux n hn hd)
    (aux _ ((tendsto_add_atTop_nat 1).comp hn) hu) ?_ ?_
  · filter_upwards [h1] with t ht
    exact div_le_div_of_nonneg_right (hF ht (ht.trans (hl t)) (hl t)) t.coe_nonneg
  · filter_upwards [h1] with t ht
    exact div_le_div_of_nonneg_right
      (hF (ht.trans (hl t)) (ht.trans ((hl t).trans (hh t))) (hh t)) t.coe_nonneg

theorem scale_limit (A : ℝ≥0 → ℝ) (d : ℕ → ℝ) {V C δ : ℝ}
    (hV : 0 < V) (hC : 0 < C) (hδ : 0 < δ)
    (hA : ∀ t, 1 ≤ t → 0 < A t) (hm : MonotoneOn A (Set.Ici 1))
    (hreg : ∀ u : ℝ≥0, 0 < u →
      Tendsto (fun t => A (u*t) / A t) atTop (𝓝 (cubeScale u)))
    (ha : Tendsto (fun n : ℕ => d n / A n ^ 3) atTop (𝓝 (24 / V^2)))
    (hd : ∀ᶠ n : ℕ in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * A n ^ 3) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun n : ℕ => d n / (n : ℝ)) atTop (𝓝 κ) ∧
      Tendsto (fun t : ℝ≥0 => A t ^ 3 / (t : ℝ)) atTop (𝓝 (κ * V^2 / 24)) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < A n ^ 3 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact pow_pos (hA _ (by exact_mod_cast hn)) _
  have hr (m : ℕ) (hm : 0 < m) :
      Tendsto (fun n : ℕ => A ↑(m*n) ^ 3 / A n ^ 3) atTop (𝓝 (m : ℝ)) := by
    have h := ((hreg m (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ≥0))).pow 3
    simpa [Function.comp_def,div_pow,cubeScale_cube] using h
  obtain ⟨κ,hκ,hl,hf⟩ := response_limit d (fun n => A n ^ 3)
    (by positivity : 0 < 24 / V^2) hC hδ hpos ha hd hr
  refine ⟨κ,hκ,hl,continuous_time_ratio (fun t => A t ^ 3) ?_ ?_⟩
  · intro x hx y hy hxy
    exact pow_le_pow_left₀ (hA x hx).le (hm hx hy hxy) _
  · rwa [show κ * V^2 / 24 = κ / (24 / V^2) by field_simp]

end
end KPZ
