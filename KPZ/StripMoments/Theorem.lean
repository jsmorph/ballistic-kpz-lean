module

public import KPZ.StripMoments.Input

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Intervals HeightMoments Response

private theorem exp_half {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, exp (-(n:ℝ)/2) ≤ d := by
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by norm_num : (0:ℝ) < 1/2)))
  filter_upwards [ht.eventually_le_const hd] with n h
  simpa only [Function.comp_apply,one_div,← div_eq_mul_inv,neg_div] using h

private theorem floor_power {n : ℕ} {t : ℝ≥0} {a : ℝ}
    (ha : 0 < a) (ht : 2 ≤ (t:ℝ)) (hn : (n:ℝ) ≤ t+1) :
    (n:ℝ)^(a/2) ≤ (t:ℝ)^a := by
  apply (rpow_le_rpow (Nat.cast_nonneg n)
    (show (n:ℝ) ≤ (t:ℝ)^2 by nlinarith) (half_pos ha).le).trans
  rw [← rpow_natCast_mul t.coe_nonneg,show (↑(2:ℕ):ℝ)*(a/2) = a by push_cast;ring]

theorem lemma_18_2 {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {p₀ : ℝ} (hs : 0 < p₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ a R : ℝ, 0 < a → 0 ≤ R → ∀ᶠ t : ℝ≥0 in atTop,
      ∀ r : ℝ, (t:ℝ)^a ≤ r → ∀ (B : Box) (U : Set ℤ), B.Nonempty →
      (B ⊆ band 0 (R*t) → p₀ ≤ process.real {ξ | clipped t B U ξ ≤ r} →
        NormBound process (clipped t B U) p (K*r)) ∧
      (∀ (D : Box) (l v : ℤ), D = Finset.Icc l v → (l:ℝ)+r ≤ v+2 →
        D ⊆ band 0 (R*t) → B ⊆ D → p₀ ≤ process.real {ξ | stripValue D t B U ξ ≤ r} →
        NormBound process (stripValue D t B U) p (K*r)) := by
  let d := min p₀ 1 / 2
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := by unfold d; linarith [min_le_right p₀ 1]
  have hd'' : 2*d ≤ p₀ := by unfold d; linarith [min_le_left p₀ 1]
  obtain ⟨K,hK,h⟩ := from_witness hp hp' (sub_nonneg.mpr hd') (sub_lt_self 1 hd)
  refine ⟨K,hK,?_⟩
  intro a R ha hR
  have hlim : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hceil := tendsto_nat_ceil_atTop.comp hlim
  filter_upwards [hlim.eventually_ge_atTop 2,
    hceil.eventually (h _ R (half_pos ha) hR),hceil.eventually (restrict_passage hR),
    hceil.eventually (exp_half hd)] with t ht hb hg hx r hr B U hB
  let n := ⌈(t:ℝ)⌉₊
  have htn : (t:ℝ) ≤ n := Nat.le_ceil _
  have hnt : (n:ℝ) ≤ t+1 := (Nat.ceil_lt_add_one t.coe_nonneg).le
  let τ := t/n
  have hn : 0 < (n:ℝ) := by linarith
  have ht' : 0 < t := NNReal.coe_pos.mp (by linarith)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast htn) (by positivity)
  have he : (n:ℝ)*τ=t := by
    rw [show τ=t/n from rfl,NNReal.coe_div,NNReal.coe_natCast,mul_div_cancel₀ _ hn.ne']
  have hn' := hb τ t he hτ hτ' hnt r ((floor_power ha ht hnt).trans hr)
  obtain ⟨hy,hz⟩ := band_inclusion hR htn
  constructor
  · intro hsub hf
    apply hn' _ (measurable_clipped _ _ _) (clipped_nonneg _ _ _) (clipped_le _ _ _)
    intro hv
    obtain ⟨l,v,hl,hw⟩ := region_wide hR htn hv
    have hB' := hsub.trans hy
    refine ⟨region R n,B,U,l,v,hl,hw,Finset.Subset.refl _,hB,hB'.trans hz,?_,
      outside_le _ _ _ _⟩
    apply (hg τ hτ' B hB' U (r+speed)).trans
    apply (add_le_add ((open_chance he hτ hτ' hnt r B U).trans
      (open_input hv B.finite_toSet hf)) hx).trans
    linarith
  intro D l v hl hw hsub hdB hf
  apply hn' _ (measurable_stripValue _ _ _ _) (stripValue_nonneg _ _ _ _) (stripValue_le _ _ _ _)
  intro hv
  refine ⟨D,B,U,l,v,hl,hw,hsub.trans (hy.trans hz),hB,hdB,?_,fun _ => le_rfl⟩
  apply ((strip_chance he hτ hτ' hnt D r B U).trans (strip_input hv B.finite_toSet hf)).trans
  linarith

end

end KPZ.Barrier.RealTime
