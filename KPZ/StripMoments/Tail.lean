module

public import KPZ.StripMoments.Error
public import KPZ.Barrier.Moments

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set

variable {τ t : ℝ≥0} {n m L : ℕ} {R c e a p q r s : ℝ} {D B : Box}
  {Z : Zone} {ω ν : Sample n} {S U : Set ℤ}

theorem compressed_tail (h : 0 < loss (1/4)) :
    ∃ C : ℝ, 10 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p < 1 → ∀ a R : ℝ, 0 < a → 0 ≤ R →
      ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ≥0, τ ≤ 1 → (n:ℝ) ≤ n*(τ:ℝ)+1 →
        ∀ r : ℝ, (n:ℝ)^a ≤ r →
        ∀ (D S : Box) (U : Set ℤ) (l v : ℤ), D = Finset.Icc l v →
          (l:ℝ)+r ≤ v+2 → D.card ≤ n^4 → D ⊆ region R n → S.Nonempty → S ⊆ D →
          (grid τ n).real {ω | ¬Crossing D ω S U (r+speed)} ≤ p →
          ∀ u : ℝ, 1 ≤ u → (grid τ n).real {ω | BigCost D ω S U (C*u*r)} ≤
            exp (-((1-p)/4)*u) + 3/(n:ℝ)^M := by
  obtain ⟨C,hC,hb⟩ := strip_tail_with h
  refine ⟨max C 10,le_max_right _ _,?_⟩
  intro p hp hp' a R ha hR M
  let q := (1+p)/2
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := by unfold q;linarith
  filter_upwards [scale_floor ha hb,compressed_error hR ha hq' M,tail_stretched ha hq hq',
    barrierError_small ha M,eventually_ge_atTop 1] with
    n hb he ht he' hn τ hτ hh r hr D S U l v hz hw hD hd hS hs hf u hu
  let m := ⌊r/100⌋₊
  let t := min u ((m:ℝ)^(0.24:ℝ))
  let k := ⌊t⌋₊
  obtain ⟨hb,hm,h₁,h₂⟩ := hb r hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : 1 ≤ (m:ℝ) := (one_le_rpow hn' (by positivity)).trans hm
  have ht' : 1 ≤ t := le_min hu (one_le_rpow hm' (by norm_num))
  have hk : 1 ≤ k := Nat.le_floor (by simpa : ((1 : ℕ) : ℝ) ≤ t)
  have hk₁ : (k:ℝ) ≤ u := (Nat.floor_le (zero_le_one.trans ht')).trans (min_le_left _ _)
  have hk₂ : (k:ℝ) ≤ (m:ℝ)^(0.24:ℝ) :=
    (Nat.floor_le (zero_le_one.trans ht')).trans (min_le_right _ _)
  have hw' : l+↑(30*m:ℕ) ≤ v-↑(30*m:ℕ) := by
    change (m:ℝ)*100 ≤ r at h₁
    have h₀ : (l:ℝ)+30*m ≤ v-30*m := by linarith
    exact_mod_cast h₀
  let δ := (1-q)/(n:ℝ)^M
  have hnM : 1 ≤ (n:ℝ)^M := one_le_pow₀ hn'
  have hd₀ : δ ≤ 1-q := div_le_self (by linarith) hnM
  have hδ : δ/(1-q)+δ ≤ 2/(n:ℝ)^M := by
    unfold δ
    have he₀ : (1-q)/(n:ℝ)^M/(1-q) = 1/(n:ℝ)^M := by
      rw [div_right_comm,div_self (sub_pos.mpr hq').ne']
    rw [he₀,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hf' : (grid τ n).real {ω | ¬Crossing D ω S U (r+speed)} + δ ≤ q := by
    unfold q at *
    linarith only [hf,hd₀]
  have hr' : r+speed ≤ 500000*(m:ℝ) := by
    have hl : r/100 < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [speed_ten,hl,hm']
  have h₃ : C*k*m ≤ max C 10*u*r := by
    have hm₀ : (m:ℝ) ≤ r := by change (m:ℝ)*100 ≤ r at h₁; linarith
    exact mul_le_mul (mul_le_mul (le_max_left _ _) hk₁ (by positivity)
      (hC.le.trans (le_max_left _ _))) hm₀ (by positivity)
      (mul_nonneg (hC.le.trans (le_max_left _ _)) (zero_le_one.trans hu))
  have h₄ := hb n k hk hk₂ D S U l v hz hw' hS hs τ δ
    (he m hm D hD hd τ hτ hh) q _ hq' hr' hf'
  apply le_trans _ (h₄.trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hh
    exact ⟨h₃.trans_lt hh.1,fun h₄ => hh.2 (h₄.mono h₃)⟩
  rw [add_assoc,show (1-p)/4=(1-q)/2 by unfold q;ring,show (3:ℝ)=1+2 by norm_num,
    add_div,← add_assoc (exp _)]
  exact add_le_add ((ht m hm u hu).trans (add_le_add le_rfl he')) hδ

end

end KPZ.Barrier.RealTime
