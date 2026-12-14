module

public import KPZ.Response.TailMoments
public import KPZ.Response.GainControl

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Equilibrium
open scoped ENNReal

variable {μ : Measure Heights} [IsProbabilityMeasure μ] {c : ℝ}

private theorem joint_tails (h : Diffusive μ) (ht : ∀ i, MeasurePreserving (translate i) μ μ)
    (hw : WidthUpper) (hc : 0 < c) (hc' : c ≤ 1) (hk : PathCostTails c)
    {m : ℕ} (hm : 24 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, 1 ≤ u →
      ∀ E : Set (Heights × Slice),
      (∀ x ω, Regular ω → WalkCosts n c u x → PathCosts n c u (reverse ω) → (x,ω) ∉ E) →
      (μ.prod (clocks n)).real E ≤ C / u^m := by
  obtain ⟨A,hA,h₁⟩ := h.walk_cost_tails ht hw hc hc' hm
  obtain ⟨B,hB,h₂⟩ := hk m
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h₁,tendsto_natCast_atTop_atTop.eventually h₂] with n hn hn'
  intro u hu E he
  have hf : MeasurePreserving Prod.fst (μ.prod (clocks n)) μ := measurePreserving_fst
  have hg : MeasurePreserving (reverse ∘ Prod.snd) (μ.prod (clocks n)) (clocks n) :=
    (reverse_clocks n).comp measurePreserving_snd
  have hi : E ≤ᵐ[μ.prod (clocks n)] Prod.fst ⁻¹' {x | ¬WalkCosts n c u x} ∪
      (reverse ∘ Prod.snd) ⁻¹' {ω | ¬PathCosts n c u ω} := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae n)] with p hp
    intro hE
    by_contra h'
    simp only [Set.mem_union,Set.mem_preimage,Set.mem_ofPred_eq,Function.comp_apply,
      not_or,not_not] at h'
    exact he _ _ hp h'.1 h'.2 hE
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hi)).trans
  apply (measureReal_union_le _ _).trans
  rw [hf.measureReal_preimage (s := {x | ¬WalkCosts n c u x})
      (walkCosts_measurable n c u).compl.nullMeasurableSet,
    hg.measureReal_preimage (s := {ω | ¬PathCosts n c u ω})
      (pathCosts_measurable n c u).compl.nullMeasurableSet,add_div]
  exact add_le_add (hn u hu) (hn' u hu)

/-- The two estimates in (sr-loc), from the passage and profile moment bounds. -/
theorem Diffusive.localized (h : Diffusive μ) (ht : ∀ i, MeasurePreserving (translate i) μ μ)
    (hw : WidthUpper) (hc : 0 < c) (hc' : c ≤ 1) (hk : PathCostTails c) :
    Localized μ := by
  intro p hp hp' M hM
  obtain ⟨k,hk'⟩ := exists_nat_ge ((M+1)*p.toReal)
  let m := k+24
  have hm : 24 ≤ m := by unfold m; omega
  have hm' : (M+1)*p.toReal ≤ m := hk'.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨C,hC,h₁⟩ := joint_tails h ht hw hc hc' hk (by omega : 24 ≤ m+2)
  let L := (1+2^m*C*shellSum)^p.toReal⁻¹
  let B := (2+12/c)*(12/c)^M
  have hL : 0 < L := by have := shellSum_pos; unfold L; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨L * max 2 B,by positivity,?_⟩
  filter_upwards [h₁,eventually_gt_atTop 0] with n hn hn'
  have ha := beta_pos (n:ℝ≥0)
  have hw' := width_pos_nat hn'
  have hm₀ : 0 < m := by omega
  constructor
  · have h₂ : L*(2*beta n) ≤ L*max 2 B * beta n := by
      rw [← mul_assoc]
      gcongr
      exact le_max_left _ _
    refine NormBound.mono ?_ h₂
    apply norm_of_tail hp hp' hm₀ hm' (by positivity) hC (gain_measurable measurable_walk _ _)
    intro u hu
    apply hn u hu
    intro x ω hω hx hpath hbad
    refine (not_lt_of_ge ((hpath.gain hω hx (zero_le_one.trans hu)).trans ?_)) hbad
    have hu' : u ≤ u^(M+1) := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hu (by linarith : 1 ≤ M+1)
    rw [← mul_assoc,mul_comm _ 2]
    gcongr
  intro R hr
  have hr' := hw'.trans_le hr
  have h₃ : L*(B*beta n*(spatialWidth n / R)^M) ≤
      L*max 2 B * beta n * (spatialWidth n / R)^M := by
    rw [← mul_assoc,← mul_assoc]
    gcongr
    exact le_max_right _ _
  refine NormBound.mono ?_ h₃
  apply norm_of_tail hp hp' hm₀ hm' (by positivity) hC
    ((gain_measurable measurable_walk _ _).sub (measurable_localGain _ _ _ _))
  intro u hu
  apply hn u hu
  intro x ω hω hx hpath
  exact not_lt_of_ge (hpath.local_error hω hx hn' hc hc' (zero_lt_one.trans_le hu)
    (zero_le_one.trans hM) hr)

end Response

end
end KPZ
