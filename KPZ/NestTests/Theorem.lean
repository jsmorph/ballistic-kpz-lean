module

public import KPZ.NestTests.Scale

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration

namespace Panels

theorem dyadic {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ≥0, 0 < d ∧ (d:ℝ) ≤ 1/1000 ∧ 3*(d:ℝ) ≤ δ ∧
      ∀ᶠ l : ℕ in atTop, ∃ k : ℤ, d * (((2:ℝ≥0)^l : ℝ≥0):ℝ) = k := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  obtain ⟨k,hk⟩ := (h.eventually_le_const (lt_min (by norm_num : (0:ℝ) < 1/1000)
    (show 0 < δ/3 by positivity))).exists
  refine ⟨((2:ℝ≥0)^k)⁻¹, by positivity, ?_, ?_, ?_⟩
  · simpa using (le_min_iff.mp hk).1
  · have he : ((2:ℝ)^k)⁻¹ ≤ δ/3 := (le_min_iff.mp hk).2
    push_cast
    linarith
  filter_upwards [eventually_ge_atTop k] with l hl
  refine ⟨(2:ℤ)^(l-k),?_⟩
  push_cast
  rw [pow_sub₀ _ (by norm_num) hl, mul_comm]

variable {Q B A ε δ ξ₀ : ℝ} {u : Option ℝ} {d : ℝ≥0}

theorem simultaneous (hQ : B+4 ≤ Q) (hB : 1 ≤ B) (hA : 1 ≤ A)
    (hu : ∀ w ∈ u, 0 < w) (he : 0 < ε) (hξ : 0 < ξ₀)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ 1/1000) (hs : 3*(d:ℝ) ≤ δ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ ξ₀ ∧ ∀ᶠ r : ℝ≥0 in atTop,
      (∃ k : ℤ, d*(r:ℝ) = k) → ∀ (N : ℝ≥0) (e : Experiment) (z : Tile),
        0 ≤ z.1-6*(r:ℝ) → z.1+6*(r:ℝ) ≤ N →
        ∃ F, Rare (box Q r z) F (ENNReal.ofReal ε) ∧ DetectsAt B A ξ d δ r N e z F u := by
  let I := indices d
  have hc : 0 < (I.card:ℝ) := by simp [I,indices,window_card]; positivity
  let η := ε/(2*I.card)
  have hη : 0 < η := by unfold η; positivity
  have hd₁ : d ≤ 1 := by exact_mod_cast (show (d:ℝ) ≤ 1 by linarith)
  obtain ⟨ξ,h₀,hξ',h⟩ := panel_bound hQ hB hA hu hη hξ hd hd₁
  refine ⟨ξ,h₀,hξ',?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with r hr h
  intro hi N e z hz hz'
  let s := (d:ℝ)*r
  let E := fun (i : ℤ) (J : Prizes) =>
    event B A ξ r N J z u (start s z i) (finish s z i)
  have hd₀ := NNReal.coe_pos.mpr hd
  have hr₀ := NNReal.coe_pos.mpr hr
  have ha (i : ℤ) (he : i ∈ I) (J : Prizes) :
      Rare (box Q r z) (E i J) (ENNReal.ofReal η) := by
    obtain ⟨hl,hu'⟩ := inside hr₀ hd₀ hd' (show s = _ from rfl) z he
    obtain ⟨hp,hq⟩ := integer hi z i
    exact h N z hz hz' _ _ hl hu' (by rw [finish,add_sub_cancel_left]) hp hq J
  let G := fun i => E i e.A ∪ E i e.B
  have hg : ∀ i ∈ I, Rare (box Q r z) (G i) (ENNReal.ofReal (η+η)) :=
    fun i he => (ha i he _).union hη.le (ha i he _)
  have hG := Rare.biUnion hg
  rw [show I.card*(η+η) = ε by unfold η; field_simp; ring] at hG
  refine ⟨_,hG, detect hr₀ hd₀ hd' hs hi ?_⟩
  intro i hi J hJ
  apply Set.Subset.trans _ (show G i ⊆ ⋃ j ∈ I, G j from
    fun _ h => Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)
  rcases hJ with rfl|rfl
  · exact Set.subset_union_left
  exact Set.subset_union_right

end Panels

theorem mesh {Q B A ε δ ξ₀ : ℝ} {u : Option ℝ}
    (hQ : B+4 ≤ Q) (hB : 1 ≤ B) (hA : 1 ≤ A) (hu : ∀ w ∈ u, 0 < w)
    (he : 0 < ε) (hξ : 0 < ξ₀) (hδ : 0 < δ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ ξ₀ ∧ ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1/1000 ∧
      ∀ᶠ l : ℕ in atTop, ∀ (N : ℝ≥0) (e : Experiment) (z : Tile),
        0 ≤ z.1-6*(((2:ℝ≥0)^l : ℝ≥0):ℝ) → z.1+6*(((2:ℝ≥0)^l : ℝ≥0):ℝ) ≤ N →
        ∃ F, Rare (box Q (2^l) z) F (ENNReal.ofReal ε) ∧
          DetectsAt B A ξ γ δ (2^l) N e z F u := by
  obtain ⟨d,hd,hd',hs,hi⟩ := Panels.dyadic hδ
  obtain ⟨ξ,h₀,hξ',h⟩ := Panels.simultaneous hQ hB hA hu he hξ hd hd' hs
  refine ⟨ξ,h₀,hξ',d,NNReal.coe_pos.mpr hd,hd',?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ≥0) < 2)).eventually h,hi] with l hl he
  exact hl he

end
end KPZ.Response.Coordinates.Nest
