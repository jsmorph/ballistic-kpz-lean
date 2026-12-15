module

public import KPZ.Response.NestClock
public import KPZ.Response.NestWeighted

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

open Shell

variable {n N : ℝ≥0} {lower : ℝ} {D M : ℕ}

theorem level_count (g : Descent) (hn : 1 ≤ log n) (hn' : 1 < (n:ℝ))
    (hg : (g.K:ℝ)^3 ≤ n) (hN : N ≤ n^2) :
    ∃ D : ℕ, (D:ℝ) ≤ 9*log n ∧ Covers g D N := by
  let D := ⌈8*log n⌉₊
  have hp : 0 ≤ log n := by linarith
  have hD : 8*log n ≤ D := Nat.le_ceil _
  refine ⟨D,by linarith only [hn,Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*log n)],?_⟩
  intro j hj
  have hh := log_le_log (NNReal.coe_pos.mpr (dyad_pos j)) (hj.trans
    ((mul_le_mul hg (show (N:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hN) N.coe_nonneg
      (zero_lt_one.trans hn').le).trans_eq (show (n:ℝ)*(n:ℝ)^2 = (n:ℝ)^3 by ring)))
  rw [dyad_real,log_pow,log_pow] at hh
  norm_num at hh
  have hj' : (j:ℝ) < D := by
    linarith only [hh,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j),
      hD,hn]
  exact_mod_cast hj'

def penalty (lower : ℝ) := 40*6400/lower

theorem rate_error (hl : 0 < lower) (hn : 6400 ≤ (n:ℝ)) (hD : (D:ℝ) ≤ 9*log n)
    (hM : lower*log n ≤ M) :
    6400 * exp ((D:ℝ) - penalty lower * M / 6400) ≤ tolerance n ^ 2 := by
  have hn' : 0 < (n:ℝ) := by linarith
  have ht : 40 * log n ≤ penalty lower * M / 6400 := by
    unfold penalty
    field_simp
    linarith only [hM]
  unfold tolerance
  rw [rpow_def_of_pos hn',← exp_nat_mul]
  conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<6400)]
  rw [← exp_add,exp_le_exp]
  norm_num
  linarith only [hD,ht,log_le_log (by norm_num) hn,log_pos (by linarith : 1 < (n:ℝ))]

theorem regular_geometry (hl : 0 < lower) :
    ∃ μ : Geometry.Modulus, ∀ K : ℝ, ∀ ⦃τ : ℝ⦄, 0 < τ → ∃ l₀ : ℕ,
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, N ≤ n^2 →
    ∀ {M : ℕ} (l : Fin M → ℕ), Function.Injective l → lower * log n ≤ M →
      (∀ i, l₀ ≤ l i) → (∀ i, 256*(dyad (l i):ℝ) ≤ N) →
    ∀ {T : Set ℝ}, T.Countable → ∀ (c : Center) (W : Fin M → Set Tile),
    law.real (Frequent 160 (fun i =>
      {x | Usable μ K τ c N (dyad (l i)) (Band.cuts T) (W i) x}))ᶜ ≤ tolerance n ^ 2 := by
  have hk : 0 < penalty lower := by unfold penalty; positivity
  obtain ⟨g⟩ := descent
  obtain ⟨d,he,hd⟩ := rows g.step.pos (by linarith only [g.step.small]) hk
  obtain ⟨μ,hμ⟩ := at_radius he
  refine ⟨μ,?_⟩
  intro K τ hτ
  obtain ⟨l₀,hl₀⟩ := eventually_atTop.1 (hμ K hτ)
  refine ⟨l₀,?_⟩
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ht.eventually_ge_atTop 6400,ht.eventually_ge_atTop ((g.K:ℝ)^3),
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with n hn hg hu N hN
    M l hi hm h₀ h₁ T hT c W
  have hn' : 6400 ≤ (n:ℝ) := hn
  obtain ⟨D,hD,hc⟩ := level_count g hu (by linarith : 1 < (n:ℝ)) hg hN
  obtain ⟨U,hU⟩ := hd (fun i => l i+3) (offset_countable c (Band.cuts_countable hT)) c W
  have hi' : Function.Injective (fun i => l i + 3) := fun _ _ h => hi (Nat.add_right_cancel h)
  have hgood := hU.usable (K := K) (τ := τ) (μ := μ) (N := N) (D := D) (l := l) hT
    (fun i y h => by
      have hh : 32*(dyad (l i+3):ℝ) ≤ N := by rw [dyad_eight]; linarith only [h₁ i]
      have hr : dyad (l i+3) = 8*dyad (l i) := NNReal.eq (by simpa using dyad_eight (l i))
      rw [← hr]
      exact hl₀ _ (by have := h₀ i; omega) hc hh h)
  apply le_trans _ ((hU.rare hk hi' D).trans (rate_error hl hn' hD hm))
  apply real_mono_ae
  filter_upwards [hgood] with x hx h
  intro hf
  apply h
  simp only [Frequent,Set.mem_ofPred_eq,KPZ.Response.Trials.total] at hf ⊢
  apply le_trans _ hf
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hu => (Finset.mem_filter.mp hi).2 (hx i hu)⟩

end Nest

end Coordinates

end Response

end
end KPZ
