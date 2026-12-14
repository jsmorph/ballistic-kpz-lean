module

public import KPZ.Stopping

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal
noncomputable section

variable {H k D : ℕ} {p δ ρ B : ℝ} {τ : ℝ≥0}

theorem RegularHorizon.cost (h : RegularHorizon p τ H D δ)
    {A E : Set (Fin H → Slice)} (hk : k ≤ D) (hA : Known k A)
    (hE : MeasurableSet E) (hr : 0 ≤ ρ) (hB : 0 ≤ B)
    (hc : tiltSpeed p * (k*(τ:ℝ)) + 2*δ ≤ B)
    (hg : ∀ᵐ ω ∂grid τ H, ω ∈ A → ω ∉ E →
      tiltSpeed p * (k*(τ:ℝ)) + 2*δ - ρ ≤ gridMax p (part 0 k ω)) :
    -ρ * (grid τ H).real A - B * (grid τ H).real E ≤
      ∫ ω in A, surplus p τ δ ω ∂grid τ H := by
  apply le_trans _ (h.prefix hk hA)
  have hi : Integrable (fun ω => gridMax p (part 0 k ω)) (grid τ H) :=
    (part_grid τ (show 0+k ≤ H by have := h.1; omega)).integrable_comp_of_integrable
      (gridMax_integrable p τ k)
  have he : Integrable (E.indicator fun _ => -B) (grid τ H) :=
    (integrable_const _).indicator hE
  calc
    _ ≤ ∫ ω in A, -ρ + E.indicator (fun _ => -B) ω ∂grid τ H := by
      rw [integral_add (integrable_const _) he.integrableOn,
        setIntegral_indicator hE,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (measureReal_mono (μ := grid τ H)
        (Set.inter_subset_right (s := A) (t := E))) hB]
    _ ≤ _ := by
      apply setIntegral_mono_ae_restrict ((integrable_const _).add he.integrableOn)
        (hi.integrableOn.sub (integrable_const _))
      have hh := (part_grid τ (show 0+k ≤ H by have := h.1; omega)).quasiMeasurePreserving.ae
        (ae_gridMax_nonneg p τ k)
      filter_upwards [ae_restrict_of_ae hh,ae_restrict_of_ae hg,ae_restrict_mem hA.1]
        with ω h₀ h₁ h₂
      simp only [Pi.add_apply,Pi.sub_apply]
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        linarith
      · rw [Set.indicator_of_notMem hω]
        linarith [h₁ h₂ hω]

theorem RegularHorizon.miss (h : RegularHorizon p τ H D δ)
    {A : Set (Fin H → Slice)} (hA : Known D A) (hB : 0 ≤ B)
    (hc : tiltSpeed p * (D*(τ:ℝ)) + 2*δ ≤ B) :
    -B * (grid τ H).real A ≤ ∫ ω in A, surplus p τ δ ω ∂grid τ H := by
  have hk := h.cost le_rfl hA (E := A) hA.1 (ρ := 0) le_rfl hB hc
    (Eventually.of_forall fun _ h₁ h₂ => (h₂ h₁).elim)
  simpa using hk

theorem sum_stopped {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : Integrable Y μ) (S : ℕ → Set Ω) (hS : ∀ j, MeasurableSet (S j))
    (h₀ : S 0 = Set.univ) (hsub : ∀ j, S (j+1) ⊆ S j) (r : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ j < n, -r j ≤ ∫ ω in S j \ S (j+1), Y ω ∂μ) :
    (∫ ω in S n, Y ω ∂μ) - ∑ j ∈ Finset.range n, r j ≤ ∫ ω, Y ω ∂μ := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    specialize ih (fun j hj => hstep j (by omega))
    have h := hstep n (by omega)
    rw [setIntegral_sdiff (hS _) hY.integrableOn (hsub n)] at h
    rw [Finset.sum_range_succ]
    linarith


theorem RegularHorizon.bound (h : RegularHorizon p τ H D δ)
    (S E : ℕ → Set (Fin H → Slice)) (t : ℕ → ℕ) (cost : ℕ → ℝ) (s : ℕ) {r C : ℝ}
    (h₀ : S 0 = Set.univ) (hsub : ∀ j, S (j+1) ⊆ S j) (hm : ∀ j, MeasurableSet (S j))
    (hstop : ∀ j < s, t j ≤ D ∧ Known (t j) (S j \ S (j+1))) (hfinal : Known D (S s))
    (hprob : ∀ j ≤ s, (grid τ H).real (S j) ≤ r^j)
    (hE : ∀ j < s, MeasurableSet (E j) ∧ (grid τ H).real (E j) ≤ C)
    (hc : ∀ j, 0 ≤ cost j) (hB : 0 ≤ B)
    (hmax : tiltSpeed p * (D*(τ:ℝ)) + 2*δ ≤ B)
    (hg : ∀ j < s, ∀ᵐ ω ∂grid τ H, ω ∈ S j \ S (j+1) → ω ∉ E j →
      tiltSpeed p * (t j*(τ:ℝ)) + 2*δ - cost j ≤ gridMax p (part 0 (t j) ω)) :
    δ ≤ B*(r^s + s*C) + ∑ j ∈ Finset.range s, cost j * r^j := by
  have hl := h.miss hfinal hB hmax
  have hf := mul_le_mul_of_nonneg_left (hprob s le_rfl) hB
  have ha := sum_stopped (surplus_integrable p τ δ H) S hm h₀ hsub
    (fun j => cost j * r^j + B*C) s
  have hx : 0 ≤ tiltSpeed p := tiltSpeed_nonneg p
  have htot := ha (by
    intro j hj
    obtain ⟨ht,hA⟩ := hstop j hj
    have hh : tiltSpeed p * (t j*(τ:ℝ)) + 2*δ ≤ B := by
      apply le_trans _ hmax
      gcongr
    apply le_trans _ (h.cost ht hA (hE j hj).1 (hc j) hB hh (hg j hj))
    have hn := (measureReal_mono (μ := grid τ H) (Set.sdiff_subset (s := S j)
      (t := S (j+1)))).trans (hprob j hj.le)
    linarith [mul_le_mul_of_nonneg_left hn (hc j),mul_le_mul_of_nonneg_left (hE j hj).2 hB])
  rw [surplus_mean, Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at htot
  linarith

end
end KPZ
