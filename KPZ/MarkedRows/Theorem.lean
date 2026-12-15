module

public import KPZ.MarkedRows.Cost

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Real

theorem sparse {A p ε : ℝ} (hA : 1 ≤ A) (hp : 1 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (Y : Fin n → ℤ → Ω → ℝ),
      (∀ i x, Measurable (Y i x)) → (∀ i x ω, 0 ≤ Y i x ω) →
      (∀ i x, ∀ u : ℝ, 1 ≤ u → μ.real {ω | u < Y i x ω} ≤ A*exp (-u)) →
      iIndepFun (fun i ω x => Y i x ω) μ →
      ∃ Z : Ω → ℝ, (∀ ω, 0 ≤ Z ω) ∧ Integrable Z μ ∧ (∫ ω, Z ω ∂μ) ≤ C*n ∧
        ∀ᵐ ω ∂μ, ∀ z : ℕ → ℤ, z 0 = 0 →
          (∑ i : Fin n, Y i (z i.val) ω ^ p) ≤ Z ω + ε*variation n z := by
  let m := ⌈p⌉₊
  obtain ⟨d,hd,hd',he⟩ := choose_penalty hε m
  have hS : 0 ≤ ∑' k, mass m k := tsum_nonneg fun k => (mass_pos m k).le
  have hA' := zero_le_one.trans hA
  refine ⟨1 + (∑' k, mass m k)*(4*exp 1*A/d),by positivity,?_⟩
  intro n Ω _ μ _ Y hm hn ht hi
  let W : Ω → Table n := fun ω i x => Y i x ω
  have hw (k : ℕ) : Rare μ W (level k) (A*exp (-(level k))) :=
    ⟨measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr (hm i),
      fun i x => ht i x _ (level_ge k),hi⟩
  obtain ⟨hj,hk,hs⟩ := cost_mean hd hd' hA' m hw
  refine ⟨fun ω => n + ∑' k, layerCost m d (W ω) k,
    fun _ => add_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => layerCost_nonneg _ _ _ _),
    (integrable_const _).add hj,?_,?_⟩
  · rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul]
    exact (add_le_add le_rfl hk).trans_eq (by ring)
  filter_upwards [hs] with ω hω using layers_bound hp (Nat.le_ceil p) (fun i x => hn i x ω)
    hd hd' he hω


theorem bernoulli {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (Y : Fin n → ℤ → Ω → ℝ),
      (∀ i x, Measurable (Y i x)) → (∀ i x ω, Y i x ω = 0 ∨ Y i x ω = 1) →
      (∀ i x, μ.real {ω | Y i x ω = 1} ≤ δ) →
      iIndepFun (fun i ω x => Y i x ω) μ →
      ∃ Z : Ω → ℝ, (∀ ω, 0 ≤ Z ω) ∧ Integrable Z μ ∧ (∫ ω, Z ω ∂μ) ≤ ε*n ∧
        ∀ᵐ ω ∂μ, ∀ z : ℕ → ℤ, z 0 = 0 →
          (∑ i : Fin n, Y i (z i.val) ω) ≤ Z ω + ε*variation n z := by
  obtain ⟨C,hC,h⟩ := sparse (A := 1) (p := 1) le_rfl le_rfl hε
  let L := max 1 (C/ε)
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hC' : C ≤ L*ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  refine ⟨exp (-L),exp_pos _,?_⟩
  intro n Ω _ μ _ Y hm hy ht hi
  let W (i : Fin n) (x : ℤ) (ω : Ω) := L*Y i x ω
  have hn (i x ω) : 0 ≤ W i x ω := by
    apply mul_nonneg hL'.le
    rcases hy i x ω with h|h <;> simp [h]
  have hw (i x) (u : ℝ) (hu : 1 ≤ u) :
      μ.real {ω | u < W i x ω} ≤ 1*exp (-u) := by
    rw [one_mul]
    by_cases h : u ≤ L
    · apply le_trans _ ((ht i x).trans (exp_monotone (neg_le_neg h)))
      refine measureReal_mono ?_
      intro ω hω
      change u < L * Y i x ω at hω
      exact (hy i x ω).resolve_left fun he => by rw [he,mul_zero] at hω;linarith
    have he : {ω | u < W i x ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false,W]
      rcases hy i x ω with hh|hh <;> rw [hh] <;> linarith
    rw [he,measureReal_empty]
    exact (exp_pos _).le
  have hj : iIndepFun (fun i ω x => W i x ω) μ :=
    hi.comp (fun _ f x => L*f x) (fun _ => by fun_prop)
  obtain ⟨Z,hZ,hk,he,hs⟩ := h μ W (fun i x => measurable_const.mul (hm i x)) hn hw hj
  refine ⟨fun ω => Z ω/L,fun ω => div_nonneg (hZ ω) hL'.le,hk.div_const _,?_,?_⟩
  · rw [integral_div,div_le_iff₀ hL']
    exact he.trans ((mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)).trans_eq (by ring))
  filter_upwards [hs] with ω hω z hz
  have hh := hω z hz
  simp only [rpow_one,W,← Finset.mul_sum] at hh
  rw [← sub_le_iff_le_add,le_div_iff₀' hL']
  have hv := mul_nonneg hε.le (variation_nonneg n z)
  linarith only [hh,mul_le_mul_of_nonneg_right hL hv]

end
end KPZ.MarkedRows
