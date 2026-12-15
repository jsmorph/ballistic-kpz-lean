module

public import KPZ.Profiles.Canonical
public import KPZ.OnePoint.Units

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Calibration Fields Profiles Interpolation Response
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {V D : ℝ≥0} {m : ℕ}

theorem variance_rate (hρ : StationarySlopes ρ)
    (h : Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ))) :
    VarianceRate (stationaryLaw ρ) V := by
  obtain ⟨ζ,hζ,hζ',he⟩ := Encounter.local_exchange Coordinates.Shell.meeting
  obtain ⟨U,_,hu,_⟩ := Brownian.from_local hρ hζ hζ' he
  have ht : Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (U:ℝ)) := by
    refine (Brownian.variance_limit hu).congr fun m => ?_
    rw [variance_eq_sub (Brownian.walk_two hρ m),stationaryLaw_centered hρ]
    simp [Brownian.varianceAt,spatialMoment]
  rwa [NNReal.eq (tendsto_nhds_unique h ht)]

theorem second (hv : VarianceRate (stationaryLaw ρ) V) :
    ∃ δ : ℝ, 0 < δ ∧
      (fun m : ℕ => (∫ w, value m w ^ 2 ∂(ρ : Measure Profile)) - V*m) =O[atTop]
        (fun m : ℕ => (m:ℝ)^(1-δ)) := by
  obtain ⟨δ,A,hd,_,ha⟩ := hv
  refine ⟨δ,hd,Asymptotics.isBigO_iff.mpr ⟨A,?_⟩⟩
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h₁ := ha m hm
  unfold spatialMoment stationaryLaw at h₁
  rw [integral_map measurable_realSlopes.aemeasurable
    ((measurable_walk (m:ℤ)).pow_const 2).aestronglyMeasurable] at h₁
  simp only [walk_realSlopes] at h₁
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg m) _),
    sub_eq_add_neg 1,Real.rpow_add (by positivity : 0 < (m:ℝ)),rpow_one,← mul_assoc]
  exact h₁

private theorem index (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ (m:ℝ) ≤ spatialWidth n ∧ spatialWidth n ≤ (m:ℝ)+1 := by
  by_cases hm : m = 0
  · refine ⟨1,by omega,?_,?_⟩
    · simpa [hm] using (spatialWidth_pos zero_lt_one).le
    simpa [hm] using spatialWidth_le 1
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  obtain ⟨s,hs,he⟩ := Mixing.time_of_width hm'
  let n : ℕ := ⌈(s:ℝ)⌉₊
  have hs₀ := zero_lt_one.trans_le hs
  have hs₁ : (m:ℝ) ≤ s := he ▸ spatialWidth_le s
  have hs₂ : s ≤ (n:ℝ≥0) := NNReal.coe_le_coe.mp (by rw [NNReal.coe_natCast]; exact Nat.le_ceil _)
  have hs₃ : (n:ℝ) < (s:ℝ)+1 := Nat.ceil_lt_add_one s.coe_nonneg
  have hn := zero_lt_one.trans_le (hs.trans hs₂)
  have hratio := (div_le_div_iff₀ (NNReal.coe_pos.mpr hn) (spatialWidth_pos hn)).mp
    (spatialWidth_ratio hs₀ hs₂).1
  rw [he,NNReal.coe_natCast] at hratio
  refine ⟨n,Nat.cast_le.mp (hs₁.trans (Nat.le_ceil _)),he ▸ spatialWidth_mono hs₀ hs₂,?_⟩
  apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr hs₀)
  linarith only [hratio,hs₁,mul_le_mul_of_nonneg_right hs₃.le (Nat.cast_nonneg m)]

theorem matching (hρ : StationarySlopes ρ) (hV : 0 < V) (hv : VarianceRate (stationaryLaw ρ) V) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Tendsto (fun m : ℕ => (m:ℝ) / spatialWidth (n m)) atTop (𝓝 1) ∧
      Tendsto (fun m : ℕ => beta (n m) / √m) atTop (𝓝 √((V:ℝ)/Drift.standardRate)) := by
  choose n hn hw hw' using index
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hh : Tendsto (fun m : ℕ => spatialWidth (n m) / m) atTop (𝓝 1) := by
    have hu := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with m hm
      exact (one_le_div (Nat.cast_pos.mpr hm)).mpr (hw m)
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    refine (div_le_div_of_nonneg_right (hw' m) hp.le).trans ?_
    simp [add_div,hp.ne',one_div]
  have hx : Tendsto (fun m : ℕ => (m:ℝ) / spatialWidth (n m)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hh.inv₀ one_ne_zero
  refine ⟨n,ht,hx,?_⟩
  have hwidth : Tendsto (fun n : ℕ => spatialWidth n / beta n ^ 2) atTop
      (𝓝 ((Drift.standardRate:ℝ)/V)) := by
    apply tendsto_of_subseq_tendsto
    intro k hk
    obtain ⟨_,_,_,_,φ,_,hl⟩ := Profiles.subsequence hρ hk
    exact ⟨φ,Brownian.width_ratio hρ hl (hl.canonical hρ) hV hv⟩
  have hr := (hwidth.comp ht).mul hx
  rw [mul_one] at hr
  have hlim := (hr.inv₀ (div_pos (NNReal.coe_pos.mpr standard_pos) (NNReal.coe_pos.mpr hV)).ne').sqrt
  rw [inv_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0,ht.eventually_gt_atTop 0] with m hm hn'
  have hw₀ := spatialWidth_pos (Nat.cast_pos.mpr hn')
  have ha := beta_pos (n m)
  simp only [Function.comp_apply]
  rw [show spatialWidth (n m) / beta (n m)^2 * ((m:ℝ)/spatialWidth (n m)) =
    m / beta (n m)^2 by field_simp,inv_div,sqrt_div (by positivity),sqrt_sq ha.le]

end
end KPZ.StationaryLimit
