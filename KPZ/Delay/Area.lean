module

public import KPZ.Delay.Midpoint

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response

variable {d : ℤ} {U H T : ℕ}

theorem pair_cell (t : ℝ≥0) (d z : ℤ) :
    ∫ b in Set.Ioc (z:ℝ) (z+1:ℝ), (Experiment.pair 0 d).priceChange t b =
      (Experiment.pair 0 d).priceChange t (half z) := by
  let F := (Experiment.pair 0 d).priceChange t
  let c := 2*half z
  have h : Integrable F volume := ((Experiment.pair 0 d).priceChange_integral t).1
  have e₁ : c-((z:ℝ)+1) = z := by unfold c half; ring
  have e₂ : c-(z:ℝ) = z+1 := by unfold c half; ring
  have hr := (h.intervalIntegrable (a := (z:ℝ)+1) (b := z)).comp_sub_left c
  rw [e₁,e₂] at hr
  have he : (∫ x in (z:ℝ)..z+1, F x + F (c-x)) =
      ∫ _x in (z:ℝ)..z+1, 2*F (half z) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact pair_reflected hx.1 hx.2 t d
  rw [intervalIntegral.integral_add h.intervalIntegrable hr,
    intervalIntegral.integral_comp_sub_left,e₁,e₂,intervalIntegral.integral_const,smul_eq_mul] at he
  rw [← intervalIntegral.integral_of_le (by linarith)]
  change (∫ x in (z:ℝ)..z+1, F x) = F (half z)
  linarith

theorem prices_le (hd : 0 < d) (t : ℝ≥0) (U : ℕ) :
    ∑ z ∈ window 0 U, (Experiment.pair 0 d).priceChange t (half z) ≤
      flatStep t (flatLevel 0) d / 2 := by
  let e := Experiment.pair 0 d
  have he : e.Separated := by
    rw [Experiment.separated_iff]
    rintro i hi
    obtain rfl : i = 0 := Finset.mem_singleton.mp hi
    exact hd
  let I := fun z : ℤ => Set.Ioc (z:ℝ) (z+1:ℝ)
  have hs : (↑(window 0 U) : Set ℤ).PairwiseDisjoint I := by
    intro i _ j _ hij
    rw [Function.onFun,Set.disjoint_left]
    rintro b ⟨hib,hbi⟩ ⟨hjb,hbj⟩
    rcases lt_or_gt_of_ne hij with h|h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith
    have : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith
  obtain ⟨hi,hint⟩ := e.priceChange_integral t
  rw [e.response_eq] at hint
  have hn := (setIntegral_le_integral (s := ⋃ z ∈ window 0 U, I z) hi
    (show 0 ≤ᵐ[volume] e.priceChange t from
      e.ordinary.mono fun _ hb => Experiment.priceChange_nonneg he t hb)).trans_eq hint
  rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hs (fun _ _ => hi.integrableOn)] at hn
  simp only [e,pair_cell,Experiment.pair_left] at hn
  exact hn

theorem charge_limit (d : ℤ) (t : ℝ≥0) (U : ℕ) :
    Tendsto (fun M => ∑ z ∈ window 0 U, increment M t d (half z)) atTop
      (𝓝 (∑ z ∈ window 0 U, (Experiment.pair 0 d).priceChange t (half z))) :=
  tendsto_finsetSum _ fun _ _ => increment_limit _ _ _

end
end KPZ.Delay
