module

public import KPZ.Short.Assembly
public import KPZ.Compression.Strip

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {b K p : ℝ}

theorem crossing_lower (hb : |b| < 1) (hK : 100 ≤ K) (hp : p < 1)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ C*s → p < crossingChance b K s n := by
  filter_upwards [Short.rare_lower hb hK hC hp] with s h n hn
  obtain ⟨B,hB⟩ := (eventually_covers 0 b (8*s) n).exists
  rw [crossingChance_eq hB]
  exact h n hn B (by simpa [Covers] using hB)

theorem above_linear (hb : |b| < 1) (hK : 100 ≤ K) (hp : p < 1) (C : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ L, FirstRare b K p s L → C*s < L := by
  filter_upwards [crossing_lower hb hK hp (show 0 < max C 1 from
    zero_lt_one.trans_le (le_max_right _ _))] with s h L hl
  by_contra! he
  exact (h L (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg s)))).not_ge
    hl.2.1

theorem length_ratio {α : Type*} {l : Filter α} {s L : α → ℕ} (hb : |b| < 1)
    (hK : 100 ≤ K) (hp : p < 1) (hs : Tendsto s l atTop)
    (hL : ∀ᶠ i in l, FirstRare b K p (s i) (L i)) :
    Tendsto (fun i => (L i : ℝ) / s i) l atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [hL, hs.eventually (above_linear hb hK hp C),
    hs.eventually (eventually_gt_atTop 0)] with i hi h hs'
  exact (le_div_iff₀ (by exact_mod_cast hs' : 0 < (s i : ℝ))).mpr (h _ hi).le

theorem first_eventually (hb : |b| < 1) (hK : 100 ≤ K) (hp : 0 < p)
    (hf : FastStrip b (slopePlus b)) :
    ∀ᶠ s : ℕ in atTop, ∃ L, FirstRare b K p s L ∧ L ≤ s^3 := by
  classical
  have hr := Compression.cubic_rare (le_refl 1) hb ⟨le_rfl,slope_order hb⟩ hf (show 0 ≤ K by linarith) hp
  simp only [one_mul] at hr
  filter_upwards [hr,eventually_ge_atTop 1] with s h hs
  have hc : 1 ≤ s^3 ∧ crossingChance b K s (s^3) ≤ p := ⟨Nat.one_le_pow _ s hs,h.le⟩
  have h₀ : ∃ n, 1 ≤ n ∧ crossingChance b K s n ≤ p := ⟨_,hc⟩
  refine ⟨Nat.find h₀, ⟨(Nat.find_spec h₀).1, (Nat.find_spec h₀).2, ?_⟩, Nat.find_min' h₀ hc⟩
  exact fun n hn hlt => lt_of_not_ge fun he => Nat.find_min h₀ hlt ⟨hn,he⟩

theorem lengths (hb : |b| < 1) (hK : 100 ≤ K) (hp : 0 < p) (hf : FastStrip b (slopePlus b)) :
    ∃ k₀ : ℕ, ∃ L : ℕ → ℕ, ∀ k, k₀ ≤ k →
      FirstRare b K p (2^k) (L k) ∧ L k ≤ (2^k)^3 := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by decide)
  obtain ⟨k₀,h⟩ := eventually_atTop.mp (ht.eventually (first_eventually hb hK hp hf))
  choose! L hL using h
  exact ⟨k₀,L,hL⟩

end
end KPZ.Records
