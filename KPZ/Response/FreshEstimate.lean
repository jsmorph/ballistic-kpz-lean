module

public import KPZ.Response.FreshPanels
public import KPZ.Response.CellTilt

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

open Calibration

def Narrow (J : Box) (D : ℝ) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, |(i:ℝ)-j| ≤ D

def panelWeight (J : Box) (z : ℝ) (t : ℝ≥0) (ω : Slice) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (z * ((J.sup fun i => seed i ω : ℕ) - speed*t)))

private theorem in_cell {J : Box} {D : ℝ} {m : ℕ} (hd : Narrow J D) (hm : D < m) :
    ∃ a : ℤ, ∀ i ∈ J, i-a ∈ cell m 0 := by
  rcases J.eq_empty_or_nonempty with hj|hj
  · exact ⟨0,by simp [hj]⟩
  refine ⟨J.min' hj,fun i hi => ?_⟩
  have hl := Finset.min'_le _ _ hi
  have hh := (abs_le.mp (hd _ hi _ (Finset.min'_mem _ hj))).2.trans_lt hm
  have hh' : i-J.min' hj < (m:ℤ) := by exact_mod_cast hh
  simpa [cell] using And.intro (sub_nonneg.mpr hl) hh'

theorem panel_le_cell {J : Box} {D z : ℝ} {m : ℕ} (t : ℝ≥0)
    (hm : 0 < m) (hz : 0 ≤ z) (hd : Narrow J D) (hl : D < m) :
    (∫⁻ ω, panelWeight J z t ω ∂clocks t) ≤ ENNReal.ofReal (cellMGF m z t) := by
  obtain ⟨a,ha⟩ := in_cell hd hl
  let e := Equiv.addRight a
  rw [cellMGF,ofReal_integral_eq_lintegral_ofReal (cellWeight_integrable hm 0 hz t)
    (ae_of_all _ fun _ => (exp_pos _).le),
    ← (relabel_clocks e t).lintegral_comp ((measurable_cellWeight _ _ _ _).ennreal_ofReal)]
  apply lintegral_mono
  intro ω
  apply ENNReal.ofReal_le_ofReal
  apply exp_monotone
  apply mul_le_mul_of_nonneg_left _ hz
  apply sub_le_sub_right
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro i hi
  simpa [e,seed_shift] using seed_le_cellMax (ha i hi) (relabel e ω)

theorem finite_le_panel (B J : Box) (t : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) :
    (∫⁻ r, tilted J z (speed*t) r ∂historyLaw B t) ≤
      ∫⁻ ω, panelWeight J z t ω ∂clocks t := by
  rw [← (clocks_in t B).lintegral_comp (measurable_of_countable _)]
  apply lintegral_mono_ae
  filter_upwards [finite_depth t] with ω hω
  apply ENNReal.ofReal_le_ofReal
  apply exp_monotone
  apply mul_le_mul_of_nonneg_left _ hz
  apply sub_le_sub_right
  apply Nat.cast_le.mpr
  exact Finset.sup_le fun i hi => ((hω i).le_seed B).trans (Finset.le_sup (f := fun i => seed i ω) hi)

def Fresh (d q c : ℝ) (t : ℝ≥0) : Prop :=
  ∀ J : Box, Narrow J (d * spatialWidth t) →
    (∫⁻ ω, panelWeight J (q / beta t) t ω ∂clocks t) ≤ ENNReal.ofReal (exp (-c))

/-- The estimate (coalescence-fresh) for any lattice set of sufficiently
small diameter, including sets obtained by translating a random center
after conditioning on the exposed path. -/
theorem fresh (hg : BetaGrowth) (hu : BetaUpperGrowth) (hk : LocalKernel 0.99) :
    ∃ d q c : ℝ, 0 < d ∧ 0 < q ∧ 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop, Fresh d q c t := by
  obtain ⟨K,hK,q,c,hq,hc,h⟩ := cell_deficit hg hu hk
  have hk₀ := zero_lt_one.trans_le hK
  have hk₁ := NNReal.coe_pos.mpr hk₀
  refine ⟨1/(K:ℝ)/2,q,c,by positivity,hq,hc,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with t ht h J hj
  have ht' := NNReal.coe_pos.mpr ht
  have hs := div_pos ht hk₀
  refine le_trans (panel_le_cell t (cellSize_pos hs) (div_pos hq (beta_pos _)).le hj ?_)
    (ENNReal.ofReal_le_ofReal h)
  have hl := (spatialWidth_ratio hs (div_le_self ht.le hK)).1
  rw [NNReal.coe_div,div_right_comm,div_self ht'.ne',div_le_div_iff₀ hk₁
    (spatialWidth_pos ht)] at hl
  refine lt_of_lt_of_le ?_ (Nat.le_ceil (spatialWidth (t/K)))
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,
    div_lt_iff₀ hk₁]
  linarith only [hl,mul_pos (spatialWidth_pos hs) hk₁]

theorem Fresh.avoidance {n : ℕ} {d q c : ℝ} {l : ℝ≥0} (h : Fresh d q c l)
    (hq : 0 < q) (B : Box) (t : Fin n → ℝ≥0) (pay : ℤ → ℝ) (x : ℤ)
    (S : Finset (Fin n)) (ht : ∀ i ∈ S, t i = l) (J : Itinerary n → Fin n → Box)
    (hJ : ∀ w, ∀ i ∈ S, Narrow (J w i) (d * spatialWidth l)) (E : ℝ) :
    panelLaw B t {r | ∃ w, r ∈ choice pay x w ∧
      Avoids x w S (J w) (q / beta l) (speed*l) E r} ≤
        ENNReal.ofReal (exp (E - S.card*c)) := by
  have hz := (div_pos hq (beta_pos l)).le
  apply avoiding_bound B t pay x S J hz E c
  intro w i hi
  rw [ht i hi]
  exact (finite_le_panel B _ l hz).trans (h _ (hJ w i hi))

end Exposure

end Response

end
end KPZ
