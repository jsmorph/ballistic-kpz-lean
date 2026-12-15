module

public import KPZ.Short.Blocks
public import KPZ.Grid

@[expose] public section

namespace KPZ.Short

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness
open scoped Witness

variable {c b s ε δ : ℝ} {m n j : ℕ} {B : Box}

theorem block_bound (hb : |b| < 1) (hs : 1 ≤ s) (hm : 2*(m : ℝ) ≤ s) (hm' : 0 < m)
    (hB : ∀ i : ℕ, i < m → band (c+b*i) (8*s) ⊆ B)
    (hp : (historyLaw (window ⌊c⌋ (10*m)) m).real {r | ¬part b ε c m r} ≤ δ) :
    (ticks (historyLaw B 1) m).real {rs | ¬Block c b s ε rs} ≤ δ := by
  have h : window ⌊c⌋ (10*m) ⊆ B :=
    (window_in_band c hb hs hm (Nat.zero_le m)).trans (hB 0 hm')
  have hg : MeasurePreserving (restrict (window ⌊c⌋ (10*m)))
      (historyLaw B m) (historyLaw (window ⌊c⌋ (10*m)) m) := ⟨.of_discrete,restrict_historyLaw h _⟩
  have hf := flatten_ticks 1 m B
  rw [mul_one] at hf
  rw [← (hg.comp hf).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet] at hp
  refine le_trans ?_ hp
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ticks_length (historyLaw B 1) m] with rs hl
  exact fun hn hx => hn (block_of_part hb hs hm hl hx)

theorem failure_add (h : m ≤ n)
    (hp : (ticks (historyLaw B 1) m).real {rs | ¬Block c b s ε rs} ≤ δ)
    (hf : (ticks (historyLaw B 1) (n-m)).real {rs | ¬Finish (c+b*m) b s ε m rs} ≤ j*δ) :
    (ticks (historyLaw B 1) n).real {rs | ¬Finish c b s ε m rs} ≤ (j+1 : ℕ)*δ := by
  rw [← (take_ticks _ h).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet] at hp
  rw [← (drop_ticks _ h).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet] at hf
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hp hf))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ticks_length (historyLaw B 1) n] with rs hl
  intro hn
  by_cases hp' : Block c b s ε (rs.take m)
  · right
    intro he
    have ht : Finish (c+b*(rs.take m).length) b s ε m (rs.drop m) := by
      rw [List.length_take, hl, min_eq_left h]
      exact he
    apply hn
    simpa using Finish.prepend hp' ht
  exact Or.inl hp'

theorem assembly_bound (hb : |b| < 1) (hs : 1 ≤ s) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hm : 2*(m : ℝ) ≤ s) (hm' : 0 < m)
    (hp : ∀ c : ℝ, (historyLaw (window ⌊c⌋ (10*m)) m).real {r | ¬part b ε c m r} ≤ δ)
    (hn : n ≤ j*m) (hB : ∀ i : ℕ, i < n → band (c+b*i) (8*s) ⊆ B) :
    (ticks (historyLaw B 1) n).real {rs | ¬Finish c b s ε m rs} ≤ j*δ := by
  have wait (k : ℕ) (c : ℝ) (n : ℕ) (hl : n ≤ m) :
      (ticks (historyLaw B 1) n).real {rs | ¬Finish c b s ε m rs} ≤ k*δ := by
    have h : ∀ᵐ rs ∂ticks (historyLaw B 1) n, Finish c b s ε m rs := by
      filter_upwards [ticks_length (historyLaw B 1) n] with rs e
      exact finish_wait c hb hε hs hm (e.le.trans hl)
    rw [measureReal_def, ae_iff.mp h, ENNReal.toReal_zero]
    positivity
  induction j generalizing n c with
  | zero =>
    rw [zero_mul] at hn
    exact wait _ _ _ (hn.trans (Nat.zero_le _))
  | succ j ih =>
    by_cases hl : n ≤ m
    · exact wait _ _ _ hl
    apply failure_add (le_of_not_ge hl)
    · exact block_bound hb hs hm hm' (fun i hi => hB i (hi.trans (lt_of_not_ge hl))) (hp c)
    · apply ih
      · rw [Nat.succ_mul] at hn
        omega
      intro i hi
      rw [show c + b*m + b*i = c + b*((m+i : ℕ) : ℝ) by push_cast; ring]
      exact hB _ (by omega)

theorem subdivision {K C p : ℝ} (hb : |b| < 1) (hK : 100 ≤ K) (hC : 0 < C) (hp : p < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ C*s →
      ∃ (j m : ℕ) (δ : ℝ), 1 ≤ (s:ℝ) ∧ 2*(m:ℝ) ≤ s ∧ 0 < m ∧ n ≤ j*m ∧
        0 ≤ δ ∧ j*δ < 1-p ∧ C⁻¹*n + 9*m < K*s ∧
        ∀ c : ℝ, (historyLaw (window ⌊c⌋ (10*m)) m).real {r | ¬part b C⁻¹ c m r} ≤ δ := by
  obtain ⟨j,hj⟩ := exists_nat_gt (3*C)
  let δ := (1-p)/((j : ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hp) (by positivity)
  have hd : (j : ℝ)*δ < 1-p := by
    have : ((j : ℝ)+1)*δ = 1-p := mul_div_cancel₀ _ (by positivity)
    linarith
  have ht := (Nat.tendsto_div_const_atTop (show 2 ≠ 0 by decide)).eventually
    (part_bound hb (inv_pos.mpr hC) hδ)
  filter_upwards [ht,eventually_ge_atTop 3] with s hpart hs
  intro n hn
  let m := s / 2
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hm : 2*(m : ℝ) ≤ s := by exact_mod_cast (show 2*m ≤ s by unfold m; omega)
  have hm' : (s : ℝ) ≤ 3*m := by exact_mod_cast (show s ≤ 3*m by unfold m; omega)
  have hl : n ≤ j*m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    calc
      _ ≤ C*(3*m) := hn.trans (mul_le_mul_of_nonneg_left hm' hC.le)
      _ = 3*C*m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _)
  have hk : C⁻¹*n + 9*m < K*s := by
    linarith [(inv_mul_le_iff₀ hC).mpr hn, mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg s)]
  exact ⟨j,m,δ,hs',hm,by unfold m; omega,hl,hδ.le,hd,hk,hpart⟩

theorem rare_lower {K C p : ℝ} (hb : |b| < 1) (hK : 100 ≤ K) (hC : 0 < C) (hp : p < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ C*s → ∀ B : Box,
      (∀ i : ℕ, i < n → band (b*i) (8*s) ⊆ B) →
      p < (grid 1 n).real {ω | RareTest b K s (slices ω B)} := by
  filter_upwards [subdivision hb hK hC hp] with s hs n hn B hB
  obtain ⟨j,m,δ,hs',hm,hm',hl,hδ,hd,hk,hpart⟩ := hs n hn
  have h := assembly_bound (B := B) (c := 0) hb hs' (inv_pos.mpr hC).le hδ hm
    hm' hpart hl (by simpa using hB)
  let A := {rs | RareTest b K s rs}
  have hf : (ticks (historyLaw B 1) n).real Aᶜ < 1-p := by
    refine lt_of_le_of_lt ?_ (h.trans_lt hd)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ticks_length (historyLaw B 1) n] with rs he
    exact fun hn hg => hn (Finish.rare hg (by rw [he]; exact hk))
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    ← (grid_slices 1 n B).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet] at hf
  change p < (grid 1 n).real ((fun ω => slices ω B) ⁻¹' A)
  linarith

end
end KPZ.Short
