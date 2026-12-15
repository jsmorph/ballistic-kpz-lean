module

public import KPZ.StripMoments.Transfer
public import KPZ.StripMoments.Tail
public import KPZ.ShapeSeparation

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Intervals HeightMoments Response

variable {τ t : ℝ≥0} {n m L : ℕ} {R c e a p q r s : ℝ} {D B : Box}
  {Z : Zone} {ω ν : Sample n} {S U : Set ℤ}

def Witness (n : ℕ) (τ t : ℝ≥0) (R r q : ℝ) (f : Timeline → ℝ) :=
  ∃ (D B : Box) (U : Set ℤ) (l v : ℤ), D = Finset.Icc l v ∧
    (l:ℝ)+r ≤ v+2 ∧ D ⊆ region R n ∧ B.Nonempty ∧ B ⊆ D ∧
    (grid τ n).real {ω | ¬Crossing D ω B U (r+speed)} ≤ q ∧
    ∀ ξ, f ξ ≤ stripValue D t B U ξ

theorem region_card (hR : 0 ≤ R) (hn : budget R ≤ n) : (region R n).card ≤ n^4 := by
  have hn' : 1 ≤ (n:ℝ) := by unfold budget at hn; linarith
  have he : ((region R n).card:ℝ) ≤ budget R*n := by
    rw [region,budget]
    exact (card_band 0 (by positivity)).trans (by linarith)
  have hh : ((region R n).card:ℝ) ≤ (n:ℝ)^4 := by
    refine he.trans ((mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans ?_)
    rw [← sq]
    exact pow_le_pow_right₀ hn' (by omega)
  exact_mod_cast hh

theorem from_witness {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ a R : ℝ, 0 < a → 0 ≤ R →
      ∀ᶠ n : ℕ in atTop, ∀ (τ t : ℝ≥0), (n:ℝ)*τ=t → 0 < τ → τ ≤ 1 → (n:ℝ) ≤ t+1 →
      ∀ r : ℝ, (n:ℝ)^a ≤ r → ∀ f : Timeline → ℝ,
      Measurable f → (∀ ξ, 0 ≤ f ξ) → (∀ ξ, f ξ ≤ speed*t) →
      (r < speed*t → Witness n τ t R r q f) → NormBound process f p (K*r) := by
  obtain ⟨C,hC,ht⟩ := compressed_tail quarter_loss
  have hv := speed_pos
  have hC' : 10 ≤ C + 2*speed := by linarith
  obtain ⟨K,M,hK,hb⟩ := norm_capped hp hp' (by linarith : 0 < (1-q)/4) hC'
  refine ⟨K,hK,?_⟩
  intro a R ha hR
  filter_upwards [ht q hq hq' a R ha hR M,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (budget R)]
    with n htail hn hB τ t he hτ hτ' hn' r hr f hf h₀ hu h
  have hr' := (one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast hn) ha.le).trans hr
  have htn : (t:ℝ) ≤ n := he.symm.le.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg n) (by exact_mod_cast hτ' : (τ:ℝ) ≤ 1))
  apply hb process n f r hr' hf
  · intro ξ
    rw [abs_of_nonneg (h₀ ξ)]
    exact (hu ξ).trans (mul_le_mul_of_nonneg_left htn hv.le)
  intro u hu'
  have hur := one_le_mul_of_one_le_of_one_le hu' hr'
  have hcost : C*u*r+2*speed ≤ (C+2*speed)*u*r := by
    linarith only [mul_le_mul_of_nonneg_left hur hv.le]
  rcases le_or_gt (speed*t) r with ht'|ht'
  · have h₁ : r ≤ (C+2*speed)*u*r := le_mul_of_one_le_left (zero_le_one.trans hr')
      (one_le_mul_of_one_le_of_one_le (by linarith) hu')
    have hh : {ξ | (C+2*speed)*u*r < |f ξ|} = ∅ := by
      refine eq_empty_of_forall_notMem fun ξ hh => ?_
      exact hh.not_ge ((abs_of_nonneg (h₀ ξ)).le.trans ((hu ξ).trans (ht'.trans h₁)))
    rw [hh,measureReal_empty]
    positivity
  obtain ⟨D,B,U,l,v,hD,hw,hd,hB',hs,hq'',hf'⟩ := h ht'
  have hc := (Finset.card_le_card hd).trans (region_card hR hB)
  apply le_trans _ ((strip_failure he hτ hτ' D (C*u*r) B U).trans
    (htail τ hτ' (by rwa [he]) r hr D B U l v hD hw hc hd hB' hs hq'' u hu'))
  refine measureReal_mono (fun ξ hh => ?_) (measure_ne_top _ _)
  exact hcost.trans_lt (hh.trans_le ((abs_of_nonneg (h₀ ξ)).le.trans (hf' ξ)))

end

end KPZ.Barrier.RealTime
