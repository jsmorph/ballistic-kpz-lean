module

public import KPZ.Response.NestWeighted
public import KPZ.Response.NestFailure
public import KPZ.Matching.Horizons

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open KPZ.Response.Trials

def exceptions {D M : ℕ} (g : Shell.Grid D M) (S : Set ℝ) (e : Experiment)
    (n N : ℝ≥0) (ρ L B ξ : ℝ) (u : Option ℝ) :=
  {p | Evidence e n N ρ L p} ∩
    (Frequent 80 fun i => (faults S e N (2^g.level i) B ξ u)ᶜ)ᶜ

theorem exceptions_measurable {D M : ℕ} {S : Set ℝ} (g : Shell.Grid D M) (hs : S.Countable)
    (e : Experiment) (n N : ℝ≥0) (ρ L B ξ : ℝ) (u : Option ℝ) :
    MeasurableSet (exceptions g S e n N ρ L B ξ u) :=
  MeasurableSet.inter (obs_evidence e n N ρ L)
    (frequent_measurable 80 fun _ => (faults_measurable hs _ _ _ _ _ _).compl).compl

def Rarely (ρ lower B : ℝ) (u : Option ℝ) :=
  ∀ ⦃ξ₀ : ℝ⦄, 0 < ξ₀ → ∃ ξ H d : ℝ, 0 < ξ ∧ ξ ≤ ξ₀ ∧ 0 < H ∧ 0 < d ∧
    ∀ b : ℝ, ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, n ≤ N → N ≤ n^2 →
    ∀ e : Experiment, ∀ {D M : ℕ} (g : Shell.Grid D M), lower*log n ≤ M →
    (∀ i, n^(1-ρ/2) ≤ 2^g.level i) → (∀ i, (2:ℝ≥0)^g.level i ≤ n^(1-ρ/4)) →
    ∀ S : Set ℝ, S.Countable → (∀ q : ℚ, (q:ℝ) ∈ S) →
    ∃ F, CoversFailure N n (exceptions g (Band.cuts S) e n N ρ ((log n)^b) B ξ u) F ∧
      law.real F ≤ H*(n:ℝ)^(-d)

variable {ρ lower B ξ ξ' w₀ : ℝ} {D M : ℕ} {g : Shell.Grid D M} {S : Set ℝ}
    {n N : ℝ≥0} {e : Experiment} {p : Sample}

theorem combine
    (hm : p ∈ Frequent 80 (fun i => (faults S e N (2^g.level i) B ξ none)ᶜ))
    (hd : p ∈ Frequent 80 (fun i => (faults S e N (2^g.level i) B ξ' (some w₀))ᶜ)) :
    p ∈ Frequent 40 (fun i => {q | ∀ ⦃J⦄, J = e.A ∨ J = e.B →
      Geometry.Meeting S q.2 q.1 N (2^g.level i) B ξ ξ' w₀ J}) := by
  let f := fun i => faults S e N (2^g.level i) B ξ none
  let h := fun i => faults S e N (2^g.level i) B ξ' (some w₀)
  let t := fun i => {q : Sample | ∀ ⦃J⦄, J = e.A ∨ J = e.B →
    Geometry.Meeting S q.2 q.1 N (2^g.level i) B ξ ξ' w₀ J}
  have hu : total (fun i => (t i)ᶜ) p ≤ total (fun i => f i) p + total (fun i => h i) p := by
    simp only [total,Finset.card_filter,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have he : p ∉ f i → p ∉ h i → p ∈ t i :=
      fun h₁ h₂ _ hJ => meet h₁ h₂ hJ
    grind
  change 40 * total (fun i => (t i)ᶜ) p ≤ M
  change 80 * total (fun i => (f i)ᶜᶜ) p ≤ M at hm
  change 80 * total (fun i => (h i)ᶜᶜ) p ≤ M at hd
  simp only [compl_compl] at hm hd
  omega

theorem reduction (h : ∀ ⦃ρ lower B : ℝ⦄, 0 < ρ → ρ < 1 → 0 < lower → 1 ≤ B →
    ∀ u : Option ℝ, (∀ w ∈ u, 0 < w) → Rarely ρ lower B u) : Shell.MeetingInput := by
  intro ρ lower B hρ hρ' hl hB
  obtain ⟨ξ,J,δ,hξ,hξ',hJ,hδ,h₁⟩ := h hρ hρ' hl hB none (by simp) zero_lt_one
  refine ⟨ξ,hξ,hξ',?_⟩
  intro w₀ hw
  obtain ⟨ξ',J',δ',hξ₁,hξ₂,hJ',hδ',h₂⟩ := h hρ hρ' hl hB (some w₀) (by simpa using hw) hξ
  obtain ⟨d,H,hd,hd₁,hH,ht⟩ := transfer hJ hδ
  obtain ⟨d',H',hd',_,hH',ht'⟩ := transfer hJ' hδ'
  refine ⟨ξ',hξ₁,hξ₂,min d d',H+H',lt_min hd hd',(min_le_left _ _).trans hd₁,
    add_pos hH hH',?_⟩
  intro b
  filter_upwards [h₁ b,h₂ b,ht,ht',eventually_ge_atTop 1] with
    n h₁ h₂ ht ht' hn N hnN hN e gap he hg D M g hm hlow hhigh S hs hq
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨F,hF,hf⟩ := h₁ N hnN hN e g hm hlow hhigh S hs hq
  obtain ⟨F',hF',hf'⟩ := h₂ N hnN hN e g hm hlow hhigh S hs hq
  have h₃ := ht N hnN hN e gap he hg hF hf
  have h₄ := ht' N hnN hN e gap he hg hF' hf'
  have hs' := Band.cuts_countable hs
  have h₀ : 0 ∈ Band.cuts S := Band.subset_cuts _ (by simpa using hq 0)
  obtain ⟨T,hT,hTm,hT₀⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (KPZ.Matching.sampled N hs'))
  have hmass : (mass e N).real T = 0 := by
    rw [Measure.real_def,show mass e N T = 0 from
      withDensity_absolutelyContinuous _ _ hT₀,ENNReal.toReal_zero]
  refine ⟨_,(hTm.union (hF.measurable.union hF'.measurable)).compl,?_,?_⟩
  · rw [compl_compl,add_mul]
    apply (measureReal_union_le _ _).trans
    rw [hmass,zero_add]
    apply (measureReal_union_le _ _).trans
    exact add_le_add (h₃.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn' (mul_le_mul_of_nonpos_left (min_le_left _ _)
        (by norm_num))) hH.le)) (h₄.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn' (mul_le_mul_of_nonpos_left (min_le_right _ _)
        (by norm_num))) hH'.le))
  intro p hp τ hb
  have hsamp : Annulus.Sampled (Geometry.horizons (Band.cuts S) p.1 N) p.2 :=
    by_contra fun hn => hp (.inl (hT hn))
  obtain ⟨hw,hh⟩ := hb.geometry hsamp (Geometry.horizons_start _ _ _)
    (Geometry.horizons_subset _ _ _ h₀) (Geometry.horizons_stop _ _ _)
  have hev : Evidence e n N ρ ((log n)^b) p :=
    ⟨hb.start,hb.stop,hb.site,hw,fun _ hJ => (hh hJ).1⟩
  exact combine (by_contra fun h => hp (.inr (.inl ⟨hev,h⟩)))
    (by_contra fun h => hp (.inr (.inr ⟨hev,h⟩)))

end Nest

end Coordinates

end Response

end
end KPZ
