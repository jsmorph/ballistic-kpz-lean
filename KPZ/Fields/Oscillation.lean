module

public import KPZ.Fields.WideWindow
public import KPZ.Fields.Offers

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Equilibrium Intervals Real

variable {ρ : ProbabilityMeasure Profile} {t s : ℝ≥0} {R r B E : ℝ}

theorem maximizing_interval (hπ : StationarySlopes ρ) (s : ℝ≥0) :
    ∀ᵐ ξ ∂joint hπ, ∀ a b i j x : ℤ, a ≤ x → x ≤ b →
      Maximizes (-s) 0 i a ξ → Maximizes (-s) 0 j b ξ →
      ∃ y, min i j ≤ y ∧ y ≤ max i j ∧ Maximizes (-s) 0 y x ξ := by
  have ht := neg_nonpos.mpr s.coe_nonneg
  have hc := sample_law hπ (time_zero s)
  filter_upwards [H_offer hπ ht,maximizing_exists hπ ht,
    hc.quasiMeasurePreserving.ae (clocks_consistent _),
    hc.quasiMeasurePreserving.ae (finite_depth _)] with ξ h hm hh hd
  have ho : Offers (fun y => H (-s) y ξ) (fun x => H 0 x ξ) (sample (-s) 0 ξ)
      (speed*(0- -(s:ℝ))) := fun x y => h y x
  intro a b i j x hx hx' hl hr
  exact ho.interval hh hd hx hx' hl hr (hm x)

private theorem maximizing_range (hπ : StationarySlopes ρ) (hs : 0 < s) (hr : 0 ≤ r) (B : ℝ) :
    ∀ᵐ ξ ∂joint hπ,
      ξ ∉ escape s (-⌊r⌋) B → ξ ∉ escape s ⌊r⌋ B →
      ∀ x : ℤ, |(x:ℝ)| ≤ r →
        ∃ y : ℤ, |(y:ℝ)| ≤ r + B*(maxSpeed*spatialWidth s) ∧ Maximizes (-s) 0 y x ξ := by
  filter_upwards [maximizing_interval hπ s,maximizing_exists hπ (neg_nonpos.mpr s.coe_nonneg)]
    with ξ h hm hl hr' x hx
  obtain ⟨i,hi⟩ := hm (-⌊r⌋)
  obtain ⟨j,hj⟩ := hm ⌊r⌋
  have h₁ : |x| ≤ ⌊r⌋ := Int.le_floor.mpr (by rwa [Int.cast_abs])
  rw [abs_le] at h₁
  obtain ⟨y,hy,hy',hh⟩ := h _ _ _ _ _ h₁.1 h₁.2 hi hj
  have h₂ := abs_le.mp (escape_radius hl hs hi)
  have h₃ := abs_le.mp (escape_radius hr' hs hj)
  rw [Int.cast_neg] at h₂
  have h₄ := Int.floor_le r
  have h₅ : 0 ≤ (⌊r⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hr
  refine ⟨y,?_,hh⟩
  rw [abs_le]
  rw [← Int.cast_le (R := ℝ),Int.cast_min] at hy
  rw [← Int.cast_le (R := ℝ),Int.cast_max] at hy'
  exact ⟨le_trans (le_min (by linarith) (by linarith)) hy,
    le_trans hy' (max_le (by linarith) (by linarith))⟩

private theorem maximizing_oscillation (hπ : StationarySlopes ρ) (s : ℝ≥0) :
    ∀ᵐ ξ ∂joint hπ, ∀ R E r : ℝ, 0 ≤ r → r ≤ R →
      Window s R E (sample (-s) 0 ξ) →
      (∀ x : ℤ, |(x:ℝ)| ≤ r → ∃ y : ℤ, |(y:ℝ)| ≤ R ∧ Maximizes (-s) 0 y x ξ) →
      ∀ x : ℤ, |(x:ℝ)| ≤ r → |H 0 x ξ - H 0 0 ξ| ≤ 2*E := by
  filter_upwards [offer_cost hπ (time_zero s)] with ξ h R E r hr hR hw hm x hx
  have hd (i j : ℤ) (hi : |(i:ℝ)| ≤ r) (hj : |(j:ℝ)| ≤ r) :
      H 0 i ξ - H 0 j ξ ≤ 2*E := by
    obtain ⟨y,hy,hiy⟩ := hm i hi
    have h₁ := (maximizing_cost hiy (time_zero s)).2
    have h₂ := hw i y (hi.trans hR) hy
    have h₃ := hw j y (hj.trans hR) hy
    linarith only [h₁,(abs_le.mp h₂.2).1,(abs_le.mp h₃.2).2,h j y h₃.1]
  have h₀ : |((0:ℤ):ℝ)| ≤ r := by simpa
  exact abs_sub_le_iff.mpr ⟨hd _ _ hx h₀,hd _ _ h₀ hx⟩

theorem oscillation_bound (hπ : StationarySlopes ρ) (ht : 0 < t) (hs : 0 < s)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (E : ℝ) (hR : r*spatialWidth t + B*(maxSpeed*spatialWidth s) ≤ R)
    {P : ℝ} (hp : ∀ x : ℤ, (joint hπ).real (escape s x B) ≤ P) :
    (joint hπ).real {ξ | 2*E < maxIncrement 0 t r ξ} ≤
      (P+P) + (clocks s).real {ω | ¬Window s R E ω} := by
  let L := r * spatialWidth t
  have hL : 0 ≤ L := mul_nonneg hr (spatialWidth_pos ht).le
  have he := (sample_law hπ (time_zero s)).measureReal_preimage
    (window_measurable s R E).compl.nullMeasurableSet
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (hp (-⌊L⌋)) (hp ⌊L⌋))) he.le))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [maximizing_range hπ hs hL B,maximizing_oscillation hπ s]
    with ξ hm ho hn
  by_contra hh
  have hw : Window s R E (sample (-s) 0 ξ) := by_contra fun h' => hh (.inr h')
  have hi := hm (fun h' => hh (.inl (.inl h'))) (fun h' => hh (.inl (.inr h')))
  have h₁ : L ≤ R := (le_add_of_nonneg_right
    (mul_nonneg hB (mul_pos maxSpeed_pos (spatialWidth_pos hs)).le)).trans hR
  obtain ⟨x,hx,he⟩ := (maxIncrement_spec 0 ht hr ξ).1
  apply (not_le_of_gt hn)
  rw [he]
  apply ho _ _ _ hL h₁ hw _ _ hx
  intro i h
  obtain ⟨y,hy,hy'⟩ := hi i h
  exact ⟨y,hy.trans hR,hy'⟩

end
end KPZ.Fields
