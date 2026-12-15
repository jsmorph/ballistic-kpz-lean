module

public import KPZ.Response.CompactExcursion
public import KPZ.Response.SeparatedPaths
public import KPZ.Response.LocalGain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

namespace Force

open Fields Ramp

variable {t : ℝ≥0} {D H p u : ℝ} {r R : ℕ}

theorem confined (B : Box) {s : History} {x : ℤ} {w : List Move}
    (h : Path (restrict B s) x w) (he : endpoint x w ∈ B) : inside B x w := by
  induction s generalizing x w with
  | nil => cases h; exact he
  | cons i s ih =>
    rw [restrict_cons] at h
    split at h
    next hi =>
      cases h with
      | skip _ hp => exact ih hp he
      | act a hp => exact ⟨hi,ih hp he⟩
    exact ih h he

theorem forcing_lower (hu : 0 ≤ u) (hH : 0 ≤ H) (t : ℝ≥0) (r R : ℕ) :
    (clocks t).real (allPairs (window 0 r) (window 0 r) (speed*t+H*beta t)) ≤
      (clocks t).real (escaped (window 0 r) t u R) +
      (historyLaw (window 0 R) t).real (forcing 0 r (speed*t+H*beta t)) := by
  let A := forcing 0 r (speed*t+H*beta t)
  have hp := (clocks_in t (window 0 R)).measureReal_preimage
    (s := A) MeasurableSet.of_discrete.nullMeasurableSet
  rw [← show (clocks t).real {ω | ω (window 0 R) ∈ A} =
    (historyLaw (window 0 R) t).real (forcing 0 r (speed*t+H*beta t)) from hp]
  apply le_trans _ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent t] with ω hc
  intro h
  by_cases he : ω ∈ escaped (window 0 r) t u R
  · exact Or.inl he
  right
  intro x hx y hy
  obtain ⟨w,hw,he',hs⟩ := h x hx y hy
  have hi : inside (window 0 R) x w := by
    by_contra hn
    apply he
    refine ⟨x,hx,w,hw,?_,hn⟩
    linarith only [hs,mul_nonneg hu (beta_pos t).le,mul_nonneg hH (beta_pos t).le]
  exact ⟨w,hw.at_box hc hi,he',hs⟩

theorem shift_forcing (t : ℝ≥0) (r R : ℕ) (z : ℤ) (A : ℝ) :
    (historyLaw (window 0 R) t).real (forcing 0 r A) ≤
      (historyLaw (window z R) t).real (forcing z r A) := by
  have h := relabel_historyLaw (Equiv.addRight z) (window 0 R) t
  rw [boxes_window] at h
  rw [← h.measureReal_preimage (s := forcing 0 r A) MeasurableSet.of_discrete.nullMeasurableSet]
  refine measureReal_mono ?_
  intro s hs x hx y hy
  have h₁ : x-z ∈ window 0 r := by simpa using hx
  have h₂ : y-z ∈ window 0 r := by simpa using hy
  obtain ⟨w,hw,he,hc⟩ := hs _ h₁ _ h₂
  have hh := hw.shift z
  have h₃ := endpoint_shift (x-z) z w
  rw [he,sub_add_cancel,sub_add_cancel] at h₃
  exact ⟨w,by simpa using hh,h₃,hc⟩

/-- The increasing event in Lemma (cl-force) of §19.  The same positive
lower bound applies at every center and with any larger test region. -/
theorem local_gain (ha : AngularContraction) (hg : BetaGrowth) (hk : LocalKernel 0.99)
    (hD : 0 < D) (hH : 0 < H) :
    ∃ p K : ℝ, 0 < p ∧ 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ r R : ℕ,
      (r:ℝ) ≤ D*spatialWidth t → K*spatialWidth t ≤ R → ∀ z : ℤ,
      p ≤ (historyLaw (window z R) t).real (forcing z r (speed*t+H*beta t)) := by
  obtain ⟨p,hp,h⟩ := compact_gain ha hg hk hD hH
  obtain ⟨K,hK,he⟩ := compact_excursion ha hg hk hD 1
  let u := 1 + 2*K/p
  have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hu' := zero_lt_one.trans_le hu
  have hu'' : K/u ≤ p/2 := by
    rw [div_le_iff₀ hu']
    unfold u
    field_simp
    linarith
  refine ⟨p/2,K*u,by positivity,by positivity,?_⟩
  filter_upwards [h,he] with t h he r R hr hR z
  have hJ : Compact t D (window 0 r) := by
    intro x hx
    rw [← cast_abs_int]
    exact (Nat.cast_le.mpr (by simpa using hx)).trans hr
  have h₀ : (0:ℤ) ∈ window 0 r := by simp
  apply le_trans _ (shift_forcing _ _ _ z _)
  have h₁ := (h _ hJ h₀).trans (forcing_lower hu'.le hH.le t r R)
  have h₂ := he _ hJ h₀ u hu R hR
  rw [pow_one] at h₂
  linarith only [h₁,h₂,hu'']

theorem available (ha : AngularContraction) (hg : BetaGrowth) (hk : LocalKernel 0.99)
    (hD : 0 < D) :
    ∃ p : ℝ, ∃ L : ℕ, 0 < p ∧ ∀ᶠ t : ℝ≥0 in atTop, Available t D p L := by
  obtain ⟨p,K,hp,hK,h⟩ := local_gain ha hg hk (by positivity : 0 < 10*(D+2))
    (by positivity : 0 < D+2)
  refine ⟨p,⌈K⌉₊,hp,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t h ht
  refine h _ _ ?_ ?_
  · have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
    have hm : (cellSize t:ℝ) ≤ 10*spatialWidth t := by simpa [shell] using shell_size ht 0
    have h₁ : 1 ≤ 10*spatialWidth t := (show (1:ℝ) ≤ cellSize t by
      exact_mod_cast cellSize_pos (zero_lt_one.trans_le ht)).trans hm
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (D+1)*cellSize t)).le.trans
    linarith only [h₁,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ D+1)]
  · rw [Nat.cast_mul]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (spatialWidth_pos
      (zero_lt_one.trans_le ht)).le (by positivity)

theorem separation (ha : AngularContraction) (hg : BetaGrowth) (hk : LocalKernel 0.99) :
    ∃ p : ℝ, ∃ L : ℕ, 0 < p ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ {n R : ℕ} {z : ℤ} {B : Box}, 0 < n → (L+1)*cellSize t ≤ R → window z (2*R) ⊆ B →
        ∀ e : Ramp.Exterior, (law B t n).real (e.separated B t n z R) ≤ Ramp.error t p n R L := by
  obtain ⟨D,hD,h⟩ := separated_paths hg hk
  obtain ⟨p,L,hp,hh⟩ := available ha hg hk hD
  refine ⟨p,L,hp,?_⟩
  filter_upwards [h,hh] with t ht he n R z B hn hR hB
  exact ht hp hn hR hB he

end Force

end Response

end
end KPZ
