module

public import KPZ.Range.Basic

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {s : ℝ≥0} {C p r D A U H G R q v d t : ℝ} {i j o : ℤ} {S : Set ℝ}
  {ω : Slice} {ρ : Timeline} {B : Box} {m k : ℕ} {w : List Move}

theorem tracks (h : Comparison.Endpoint.Hypotheses) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ S : Set ℝ, S.Countable → ∀ s : ℝ≥0, 1 ≤ s →
      0 ∈ S → (s:ℝ) ∈ S → ∀ r : ℝ, 1 ≤ r →
        Except process (C*exp (-r)) (Tracks s C p r S) := by
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  have he : (1:ℝ)/2 ≤ 1 := by norm_num
  obtain ⟨C,p,hC,hp,hm⟩ := master h hq (by norm_num : (0:ℝ) < 1/2) he
  have hc := zero_lt_one.trans_le hC
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨D,hD,hd⟩ := control (q := 1/2) (ε := 1/2) h.growth hc hp' zero_le_one
    (le_refl (0:ℝ))
  obtain ⟨F,G,hF,hG,hl⟩ := location h.window h.growth hq le_rfl hc hp' zero_le_one
    (le_refl (0:ℝ))
  let E := 1+F*1+G
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨U,hU,hu⟩ := control (q := 1/2) (ε := 1/2) h.growth hc hp' hE.le hp'.le
  let H := max C (max (D+1) (1+F*(1+U)+G))
  have h₁ : C ≤ H := le_max_left _ _
  have h₂ : D+1 ≤ H := le_max_of_le_right (le_max_left _ _)
  have h₃ : 1+F*(1+U)+G ≤ H := le_max_of_le_right (le_max_right _ _)
  have h₄ : E ≤ H := by unfold E; linarith only [h₃,mul_pos hF hU]
  refine ⟨H,p,hC.trans h₁,hp,?_⟩
  intro S hS s hs h₀ h₅ r hr
  apply ((hm S hS s hs r hr).mono (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)).imp
  intro ρ hM x y hx hy q hQ
  have hs' := zero_lt_one.trans_le hs
  have hr' := zero_lt_one.trans_le hr
  have hβ := beta_pos s
  have hs₀ : Slab S s 0 s := ⟨h₀,h₅,neg_nonpos.mpr s.coe_nonneg,NNReal.coe_pos.mpr hs',le_rfl⟩
  have hi : Near s 1 x := by simpa [Near] using hx
  obtain ⟨_,h₆⟩ := hd hs hr hM hs₀ x y (.inl (by simpa using hi))
  have h₇ : -(D*r^p*beta s) ≤ passage 0 s x y ρ := estimate_floor hq he (by positivity) h₆
  obtain ⟨v,hv,hv',hvQ⟩ := charge_pow hp' hr h₂ hD.le (h₇.trans hQ)
  have hv₀ := hr.trans hv
  have hv₁ := zero_lt_one.trans_le hv₀
  have hv₂ : 0 ≤ v^p := by positivity
  have hv₃ : Near s (1*v^(0:ℝ)) x := by simpa using hi
  have hV : Master (1/2) (1/2) C p S s v ρ := larger hM hv
  have h₈ : passage 0 s x y ρ ≤ 1*v^p*beta s := by simpa using hQ.trans hvQ
  have ho : Near s (E*v^p) y := confine hs' hv₀ hp' zero_le_one hF.le hi h₈
    (hl hs hv₀ hV hs₀ hv₃ hy)
  rw [hv']
  refine ⟨hv₂,hi.mono hs' (one_le_mul_of_one_le_of_one_le (hC.trans h₁)
    (one_le_rpow hv₀ hp'.le)),ho.mono hs' (mul_le_mul_of_nonneg_right h₄ hv₂),?_⟩
  intro u hu₀ hu₁ hu₂ j hj _ hjQ
  obtain ⟨_,h₉⟩ := hu hs hv₀ hV (hs₀.last hu₀ hu₁.le hu₂) j y (.inr ho)
  have h₁₀ : -(U*v^p*beta s) ≤ passage u s j y ρ := estimate_floor hq he (by positivity) h₉
  have h₁₁ : passage 0 u x j ρ ≤ (1+U)*v^p*beta s := by linarith only [hvQ,hjQ,h₁₀]
  exact (confine hs' hv₀ hp' zero_le_one hF.le hi h₁₁
    (hl hs hv₀ hV (hs₀.first hu₀ hu₁ hu₂.le) hv₃ hj)).mono hs'
    (mul_le_mul_of_nonneg_right h₃ hv₂)

end
end KPZ.Range
