module

public import KPZ.Barrier.Rates

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

theorem strip_stretched (h : 0 < loss (1/4)) :
    ∃ C : ℝ, 10 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p < 1 → ∀ a : ℝ, 0 < a →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^a ≤ r →
      ∀ (D S : Box) (U : Set ℤ) (l v : ℤ), D = Finset.Icc l v →
      (l:ℝ)+r ≤ v → D.card ≤ n^4 → S.Nonempty → S ⊆ D →
      (grid 1 n).real {ω | ¬Crossing D ω S U r} ≤ p →
      ∀ u : ℝ, 1 ≤ u → (grid 1 n).real {ω | BigCost D ω S U (C*u*r)} ≤
        exp (-((1-p)/4)*u) + 3*barrierError a n := by
  obtain ⟨C,hC,hb⟩ := strip_tail h
  refine ⟨max C 10,le_max_right _ _,?_⟩
  intro p hp hp' a ha
  let q := (1+p)/2
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := by unfold q;linarith
  filter_upwards [scale_floor ha hb,stripError_stretched ha hq',tail_stretched ha hq hq',
    eventually_ge_atTop 1] with n hb he ht hn r hr D S U l v hz hw hD hS hs hf u hu
  let m := ⌊r/100⌋₊
  let t := min u ((m:ℝ)^(1/16:ℝ))
  let k := ⌊t⌋₊
  obtain ⟨hb,hm,h₁,h₂⟩ := hb r hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : 1 ≤ (m:ℝ) := (one_le_rpow hn' (by positivity)).trans hm
  have ht' : 1 ≤ t := le_min hu (one_le_rpow hm' (by norm_num))
  have hk : 1 ≤ k := Nat.le_floor (by simpa : ((1 : ℕ) : ℝ) ≤ t)
  have hk₁ : (k:ℝ) ≤ u := (Nat.floor_le (zero_le_one.trans ht')).trans (min_le_left _ _)
  have hk₂ : (k:ℝ) ≤ (m:ℝ)^(1/16:ℝ) :=
    (Nat.floor_le (zero_le_one.trans ht')).trans (min_le_right _ _)
  have hw' : l+↑(30*m:ℕ) ≤ v-↑(30*m:ℕ) := by
    change (m:ℝ)*100 ≤ r at h₁
    have h₀ : (l:ℝ)+30*m ≤ v-30*m := by linarith
    exact_mod_cast h₀
  obtain ⟨he₁,he₂⟩ := he m hm D hD
  have hf' : (grid 1 n).real {ω | ¬Crossing D ω S U r} + stripError n m D ≤ q := by
    unfold q at *
    linarith only [hf,he₁]
  have h₃ : C*k*m ≤ max C 10*u*r := by
    have hm₀ : (m:ℝ) ≤ r := by change (m:ℝ)*100 ≤ r at h₁; linarith
    exact mul_le_mul (mul_le_mul (le_max_left _ _) hk₁ (by positivity)
      (hC.le.trans (le_max_left _ _))) hm₀ (by positivity)
      (mul_nonneg (hC.le.trans (le_max_left _ _)) (zero_le_one.trans hu))
  apply le_trans _ ((hb n k hk hk₂ D S U l v hz hw' hS hs q r hq' h₂ hf').trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hh
    exact ⟨h₃.trans_lt hh.1,fun h₄ => hh.2 (h₄.mono h₃)⟩
  rw [add_assoc,show (1-p)/4=(1-q)/2 by unfold q;ring,show (3:ℝ)=1+2 by norm_num,
    add_mul,one_mul,← add_assoc (exp _)]
  exact add_le_add (ht m hm u hu) he₂

theorem strip_exponential (h : 0 < loss (1/4)) :
    ∃ C : ℝ, 10 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p < 1 → ∀ a : ℝ, 0 < a → ∀ M : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^a ≤ r →
      ∀ (D S : Box) (U : Set ℤ) (l v : ℤ), D = Finset.Icc l v →
      (l:ℝ)+r ≤ v → D.card ≤ n^4 → S.Nonempty → S ⊆ D →
      (grid 1 n).real {ω | ¬Crossing D ω S U r} ≤ p →
      ∀ u : ℝ, 1 ≤ u → (grid 1 n).real {ω | BigCost D ω S U (C*u*r)} ≤
        exp (-((1-p)/4)*u) + 3/(n:ℝ)^M := by
  obtain ⟨C,hC,h⟩ := strip_stretched h
  refine ⟨C,hC,?_⟩
  intro p hp hp' a ha M
  filter_upwards [h p hp hp' a ha,barrierError_small ha M] with n hn he
    r hr D S U l v hz hw hD hS hs hf u hu
  apply (hn r hr D S U l v hz hw hD hS hs hf u hu).trans
  rw [div_eq_mul_one_div (3:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))

end
end KPZ.Barrier
