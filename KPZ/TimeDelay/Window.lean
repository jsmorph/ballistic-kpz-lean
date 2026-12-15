module

public import KPZ.TimeDelay.Limit

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Profiles Intrinsic KPZDirectedLandscape Geodesics Drift ReferenceShape

variable {C A r x y : ℝ} {Q : FieldLaw}

theorem reference_window (ha : Reference.Approximation Q) (hQ : Laws.Limit Q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A r : ℝ, 0 ≤ A → 1 ≤ r →
      Except (Q : Measure Passage) (C*exp (-r))
        (InWindow A (1+C*(r+log (2+A))^2)) := by
  let C := max mass (max (allowance (1/2)) 1)
  have h₁ : mass ≤ C := le_max_left _ _
  have h₂ : allowance (1/2) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,h₃,?_⟩
  intro A r hA hr
  have h := grid_bound ha hQ.toInvariants (hQ.geometry.mono fun _ h => h.planar)
    unitTime 0 hr
  apply (h.mono (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)).imp
  intro F hF x hx y hy
  have hw := hF.shape hr (by norm_num : (0:ℝ) < 1/2) h₂ x y x (Or.inl rfl)
  have hw₀ : canonicalWidth unitTime = 1 := one_rpow _
  have ha₀ : canonicalHeight unitTime = 1 := one_rpow _
  have ht : unitTime.val = 1 := rfl
  simp only [hw₀,ha₀,sub_zero,div_one,mul_one,ht,squareCost_apply,one_mul,
    rpow_two] at hw
  apply hw.trans_lt
  have hl := log_le_log (by positivity : 0 < 2+|x|)
    (add_le_add_right (abs_le.mpr hx) (2:ℝ))
  have hp : 0 ≤ r+log (2+|x|) := add_nonneg (by linarith)
    (log_nonneg (by linarith [abs_nonneg x]))
  have h₄ : C*(r+log (2+|x|))^2 ≤ C*(r+log (2+A))^2 := by gcongr
  linarith

theorem deposition_window :
    ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 1 ≤ C ∧ ∀ A r : ℝ, 0 ≤ A → 1 ≤ r →
      ∀ᶠ n : ℕ in atTop, Except (Spatial.layerLaw n (b*(n:ℝ)^(2/3:ℝ))
        (c*cubeScale n) : Measure Passage) (2*C*exp (-r))
        (InWindow A (1+C*(r+log (2+A))^2)) := by
  obtain ⟨Q,_,hQ,_,ha,_,hp,_⟩ := Landscape.convergence
  obtain ⟨C,hC,h⟩ := reference_window ha hQ
  obtain ⟨_,_,_,b,c,_,_,_,hb,hc,_,_,_,_,_,hh,hw,_⟩ := fixed_units
  obtain ⟨hu,hv⟩ := FlatProfile.ratios hb hc hh hw
  obtain ⟨B,hs,_⟩ := FlatProfile.scales
  have hp' := FlatProfile.layers hs (k := id) tendsto_id hp hu hv
  refine ⟨b,c,C,hb,hc,hC,?_⟩
  intro A r hA hr
  have hc' := zero_lt_one.trans_le hC
  exact window_sample Q hp' (by positivity) (by linarith [mul_pos hc' (exp_pos (-r))])
    (h A r hA hr)

end
end KPZ.TimeDelay
