module

public import KPZ.Mixing.Starts

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Comparison.Endpoint Response Equilibrium Real

variable {s : ℝ≥0} {ρ : ProbabilityMeasure Profile} {ω : Slice} {x : Heights} {ℓ : ℕ}
  {R A D E : ℝ}

private theorem envelope (hs : 0 < s) (hω : Regular ω) (hA : A ≤ D)
    (h₀ : Start s A 0 (x,ω)) (hℓ : Start s A ℓ (x,ω)) :
    ∀ i : ℤ, 0 ≤ i → i ≤ ℓ →
      InEnvelope (initial x) (evolved x ω) (reverse ω) 0
        (-⌊D*spatialWidth s⌋) ⌊D*spatialWidth s⌋ i := by
  have ha (i : ℤ) (hi : Start s A i (x,ω)) :
      InEnvelope (initial x) (evolved x ω) (reverse ω) 0
        (-⌊D*spatialWidth s⌋) ⌊D*spatialWidth s⌋ i := by
    obtain ⟨j,hj,he⟩ := hi
    have hh := hj.trans (mul_le_mul_of_nonneg_right hA (spatialWidth_pos hs).le)
    rw [← Int.cast_abs,← Int.le_floor,abs_le] at hh
    exact ⟨j,hh.1,hh.2,he⟩
  intro i hi hi'
  exact inEnvelope_between hω.1 hω.2 (evolution_offers hω x) hi hi'
    (ha _ h₀) (ha _ hℓ) (evolution_offer hω _ _)

theorem variation_of_box (hs : 0 < s) (hℓ : (ℓ:ℝ) ≤ spatialWidth s)
    (hD : 1 ≤ D) (hA : A ≤ D) (hR : R ≤ D)
    (hω : Regular ω) (h₀ : Start s A 0 (x,ω)) (h₁ : Start s A ℓ (x,ω))
    (hf : Flat s R ω) (hg : BoundedBox false s D E (reverse ω)) :
    gradientTotal ℓ (x,ω) ≤ 4 * E := by
  let r := ⌊D*spatialWidth s⌋
  have hw := (spatialWidth_pos hs).le
  have hℓ' : |((ℓ:ℤ):ℝ)| ≤ spatialWidth s := by simpa using hℓ
  have hz : |((0:ℤ):ℝ)| ≤ spatialWidth s := by simpa
  have hh := le_mul_of_one_le_left hw hD
  have hr : |(r:ℝ)| ≤ D*spatialWidth s := by
    rw [abs_of_nonneg (show 0 ≤ (r:ℝ) by exact_mod_cast (Int.floor_nonneg.mpr (hw.trans hh)))]
    exact Int.floor_le _
  have hr' : |((-r:ℤ):ℝ)| ≤ D*spatialWidth s := by simpa using hr
  have hb := hg 0 r (hz.trans hh) hr
  have hc := hg ℓ (-r) (hℓ'.trans hh) hr'
  apply (variation_le hω.1 hω.2 (evolution_offers hω x) (evolution_offers hω 0)
    (show passageScore 0 r (reverse ω) ≠ ⊥ from hb.1)
    (show passageScore ℓ (-r) (reverse ω) ≠ ⊥ from hc.1)
    (envelope hs hω hA h₀ h₁)
    (envelope (x := 0) hs hω hR (hf _ hz).1 (hf _ hℓ').1)).trans
  have h (i j : ℤ) (hi : |(i:ℝ)| ≤ spatialWidth s) (hj : |(j:ℝ)| ≤ D*spatialWidth s) :
      |speed*s-score0 i j (reverse ω)| ≤ E := (hg i j (hi.trans hh) hj).2
  linarith only [abs_le.mp (h _ _ hz hr),abs_le.mp (h _ _ hz hr'),
    abs_le.mp (h _ _ hℓ' hr),abs_le.mp (h _ _ hℓ' hr')]


private theorem grow (hu : 1 ≤ R) (hA : 0 < A) (hD : A ≤ D) {p q : ℝ} (hp : p ≤ q) :
    A*R^p ≤ D*R^q :=
  mul_le_mul hD (rpow_le_rpow_of_exponent_le hu hp)
    (rpow_nonneg (zero_le_one.trans hu) _) (hA.le.trans hD)

open Intervals

theorem variation_tail (hρ : StationarySlopes ρ) :
    ∃ C p δ : ℝ, 0 < C ∧ 0 < p ∧ 0 < δ ∧ ∀ᶠ s : ℝ≥0 in atTop,
      ∀ ℓ : ℕ, (ℓ:ℝ) ≤ spatialWidth s → ∀ u : ℝ, 1 ≤ u → u ≤ (s:ℝ)^δ →
        ((stationaryLaw ρ).prod (clocks s)).real
          {z | C*u^p*beta s < gradientTotal ℓ z} ≤ C*exp (-u) := by
  obtain ⟨A,p,hA,hp,ha⟩ := starts hρ
  obtain ⟨R,q,d,hR,hq,hd,hf⟩ := flat
  obtain ⟨B,v,δ,hB,hv,hδ,hg⟩ := Range.estimates.compact
    (hA.trans (le_max_left A R)) (hp.le.trans (le_max_left p q))
  have hA' := zero_lt_one.trans_le hA
  have hR' := zero_lt_one.trans_le hR
  let C := 2*A + R + 4*B
  refine ⟨C,v,min d δ,by unfold C; positivity,hv,by positivity,?_⟩
  filter_upwards [hf,hg,eventually_ge_atTop 1] with s hf hg hs ℓ hℓ u hu hu'
  have hs' := zero_lt_one.trans_le hs
  have hu₀ := zero_lt_one.trans_le hu
  have ht : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hℓ' : |((ℓ:ℤ):ℝ)| ≤ spatialWidth s := by simpa using hℓ
  have hz : |((0:ℤ):ℝ)| ≤ spatialWidth s := by simpa using (spatialWidth_pos hs').le
  have hw := ha _ hs _ hu
  have h₁ := hf _ hu (hu'.trans (rpow_le_rpow_of_exponent_le ht (min_le_left _ _)))
  have h₂ := hg _ hu (hu'.trans (rpow_le_rpow_of_exponent_le ht (min_le_right _ _))) false
  have h₃ := (((h₁.and (h₂.pull (reverse_clocks s))).and
    (Comparison.Endpoint.Except.of_ae (regular_ae s))).pull
    (measurePreserving_snd.comp (coupled_law hρ s)))
  have m := measurableSet_lt (measurable_const (a := C*u^v*beta s)) (measurable_gradientTotal ℓ)
  rw [← (coupled_law hρ s).measureReal_preimage m.nullMeasurableSet]
  have h := ((hw _ hz).and (hw _ hℓ')).and h₃
  refine le_trans ?_ (h.mono (d := C*exp (-u)) ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro z h₀ hh
    obtain ⟨⟨h₀',hℓ'⟩,⟨hf',hg'⟩,hω⟩ := hh
    have hD : 1 ≤ max A R*u^(max p q) := one_le_mul_of_one_le_of_one_le
      (hA.trans (le_max_left _ _)) (one_le_rpow hu (hp.le.trans (le_max_left _ _)))
    have he := variation_of_box hs' hℓ hD
      (grow hu hA' (le_max_left _ _) (le_max_left _ _))
      (grow hu hR' (le_max_right _ _) (le_max_right _ _))
      hω h₀' hℓ' hf' hg'
    apply not_lt_of_ge (he.trans ?_) h₀
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold C; linarith) (rpow_pos_of_pos hu₀ _).le) (beta_pos _).le
  unfold C
  linarith only [mul_nonneg hB.le (exp_pos (-u)).le]

end
end KPZ.Mixing
