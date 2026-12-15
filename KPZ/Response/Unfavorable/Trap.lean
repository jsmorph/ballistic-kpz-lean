module

public import KPZ.Response.Unfavorable.Panels

@[expose] public section

namespace KPZ.Response.Unfavorable

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Force
noncomputable section

variable {H D u : ℝ}

theorem trapped_prob (hH : H ≤ u) (t : ℝ≥0) (J B : Box) (R : ℕ) :
    1 - (clocks t).real (escaped J t u R) ≤
      (historyLaw B t).real (trapped J B (window 0 R) (speed*t - H*beta t)) := by
  rw [sub_le_comm,← probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    ← (clocks_in t B).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent t] with ω hω
  intro h
  by_contra he
  apply h
  intro x hx w hw hi hs
  by_contra hn
  exact he ⟨x,hx,w,hi.segment hω hw,
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hH (beta_pos t).le) _).trans hs,hn⟩

theorem finite_loss (ha : AngularContraction) (hg : BetaGrowth) (hu : BetaUpperGrowth)
    (hk : LocalKernel 0.99) (hD : 0 < D) (hH : 0 < H) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ J, Compact t D J → 0 ∈ J → ∀ B : Box,
      a ≤ (historyLaw B t).real (low J B (speed*t - H*beta t)) := by
  obtain ⟨K,hK,he⟩ := compact_excursion ha hg hk hD 1
  let u := 1+H+2*K
  have hu₀ : 0 < u := by unfold u; positivity
  have hu₁ : 1 ≤ u := by unfold u; linarith
  have huH : H ≤ u := by unfold u; linarith
  have herr : K/u^1 ≤ 1/2 := by
    rw [pow_one,div_le_iff₀ hu₀]
    unfold u
    linarith
  obtain ⟨a,hp,h⟩ := confined_loss hg hu hk (show 0 < K*u+1 by positivity) hH
  refine ⟨1/2*a,by positivity,?_⟩
  filter_upwards [he,h,(spatialWidth_tendsto hg).eventually_ge_atTop 1] with
    t he h hw J hJ hJ₀ B
  let R := ⌈K*u*spatialWidth t⌉₊
  have hE : Compact t (K*u+1) (window 0 R) := by
    intro x hx
    rw [← cast_abs_int]
    have hr : x.natAbs ≤ R := by simpa using hx
    refine (Nat.cast_le.mpr hr).trans ?_
    have ht := zero_lt_one.trans_le hw
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ K*u*spatialWidth t)).le.trans ?_
    rw [add_mul,one_mul]
    exact add_le_add_right hw _
  have he' := (he J hJ hJ₀ u hu₁ R (Nat.le_ceil _)).trans herr
  have h₁ := (show 1/2 ≤ 1 - (clocks t).real (escaped J t u R) from by linarith only [he']).trans
    (trapped_prob huH t J B R)
  refine (mul_le_mul h₁ (h _ hE B) hp.le measureReal_nonneg).trans ?_
  refine (harris (trapped_down ..) (low_down ..) B t).trans (measureReal_mono ?_)
  exact fun _ h => low_of_trapped h.1 h.2

end
end KPZ.Response.Unfavorable
