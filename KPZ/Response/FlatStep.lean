module

public import KPZ.Response.FlatOscillation
public import KPZ.Response.Mixed

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℝ≥0} {R : ℕ} {g ε : ℝ}
  {I : Finset ℤ} {z : ℤ → ℤ} {j s t : ℤ}

def priceGap (F : ℤ → Ω → ℝ) (j : ℤ) (I : Finset ℤ) (hI : I.Nonempty)
    (z : ℤ → ℤ) (f : ℤ → ℝ) : Ω → ℝ :=
  pricedMax (F ∘ z) I hI f - F j

theorem measurable_priceGap {F : ℤ → Ω → ℝ} (hF : ∀ i, Measurable (F i))
    (j : ℤ) (hI : I.Nonempty) (z : ℤ → ℤ) (f : ℤ → ℝ) :
    Measurable (priceGap F j I hI z f) :=
  (pricedMax_measurable (fun i => hF (z i)) hI f).sub (hF j)

def flatSecond (N : ℝ≥0) (U : Slice → ℝ) (j : ℤ) : ℝ :=
  ∫ ω, (U ω - flatLevel j ω)^2 ∂clocks N

def flatStep (N : ℝ≥0) (U : Slice → ℝ) (j : ℤ) : ℝ :=
  flatSecond N U (j+1) - flatSecond N U j

/-- The difference of (plb-step) for a priced list and a singleton,
with the same right-hand site in both experiments. -/
def StepVariation (N : ℝ≥0) (R : ℕ) (g ε : ℝ) : Prop :=
  ∀ s : ℤ, s ∈ window 0 R → ∀ (I : Finset ℤ) (hI : I.Nonempty) (z : ℤ → ℤ),
    (∀ i ∈ I, z i ∈ window 0 R ∧ g ≤ (s:ℝ) - z i) → ∀ f : ℤ → ℝ,
      ∀ j : ℤ, j ∈ window 0 R → g ≤ (s:ℝ) - j →
        |flatStep N (pricedMax (flatLevel ∘ z) I hI f) s - flatStep N (flatLevel j) s| ≤ 2*ε

theorem flatLevel_two (N : ℝ≥0) (i : ℤ) : MemLp (flatLevel i) 2 (clocks N) :=
  (memLp_two_iff_integrable_sq (measurable_flatLevel i).aestronglyMeasurable).mpr
    (seed_pow_integrable _ _ _)

private theorem flat_second_difference {U : Slice → ℝ} (hU : MemLp U 2 (clocks N))
    (j s t : ℤ) :
    (flatSecond N U t - flatSecond N (flatLevel j) t) -
      (flatSecond N U s - flatSecond N (flatLevel j) s) =
    -2 * ∫ ω, (U ω - flatLevel j ω)*(flatLevel t ω - flatLevel s ω) ∂clocks N := by
  have h₁ (i) := (hU.sub (flatLevel_two N i)).integrable_sq
  have h₂ (i) := ((flatLevel_two N j).sub (flatLevel_two N i)).integrable_sq
  unfold flatSecond
  simp only [Pi.sub_apply] at h₁ h₂
  rw [← integral_sub (h₁ t) (h₂ t),← integral_sub (h₁ s) (h₂ s),
    ← integral_sub ((h₁ t).sub' (h₂ t)) ((h₁ s).sub' (h₂ s)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  ring

private theorem telescope {F : ℤ → ℝ} (hst : s ≤ t)
    (h : ∀ i : ℤ, s ≤ i → i < t → |F (i+1) - F i| ≤ ε) :
    |F t - F s| ≤ ((t:ℝ)-s)*ε := by
  let m := (t-s).toNat
  have he : s + m = t := by unfold m; omega
  have he' : (m:ℝ) = (t:ℝ) - s := by
    rw [← Int.cast_sub]
    exact_mod_cast (show (m:ℤ) = t-s by omega)
  have hh := Finset.sum_range_sub (fun k : ℕ => F (s+k)) m
  simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,← add_assoc,he] at hh
  rw [← hh,← he']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← Finset.card_range m,← Finset.sum_const,Finset.card_range]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_range] at hk
  exact h _ (by omega) (by omega)

theorem StepVariation.mixed (h : StepVariation N R g ε)
    (hj : j ∈ window 0 R) (hs : s ∈ window 0 R) (ht : t ∈ window 0 R)
    (hst : s ≤ t) (hg : g ≤ (s:ℝ) - j) (hI : I.Nonempty)
    (hz : ∀ i ∈ I, z i ∈ window 0 R ∧ z i ≤ j) (f : ℤ → ℝ) :
    |∫ ω, priceGap flatLevel j I hI z f ω * (flatLevel t ω - flatLevel s ω) ∂clocks N| ≤
      ((t:ℝ)-s)*ε := by
  let U := pricedMax (flatLevel ∘ z) I hI f
  have hU : MemLp U 2 (clocks N) :=
    memLp_pricedMax (fun i => flatLevel_two N (z i)) hI f
  let F := fun i => flatSecond N U i - flatSecond N (flatLevel j) i
  have hh (i : ℤ) (hi : s ≤ i) (hi' : i < t) : |F (i+1) - F i| ≤ 2*ε := by
    have hi₀ : i ∈ window 0 R := by
      rw [mem_window] at hs ht ⊢
      omega
    have hsi : (s:ℝ) ≤ i := by exact_mod_cast hi
    have h₁ := h i hi₀ I hI z (fun a ha => ⟨(hz a ha).1,by
      linarith only [hg,hsi,(Int.cast_le.mpr (hz a ha).2 : (z a:ℝ) ≤ j)]⟩)
      f j hj (by linarith)
    rw [show F (i+1) - F i = flatStep N U i - flatStep N (flatLevel j) i by
      unfold F flatStep; ring]
    exact h₁
  have he := telescope hst hh
  unfold F at he
  rw [flat_second_difference hU,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  change |∫ ω, (U ω - flatLevel j ω)*(flatLevel t ω - flatLevel s ω) ∂clocks N| ≤ _
  linarith only [he]

end Response

end
end KPZ
