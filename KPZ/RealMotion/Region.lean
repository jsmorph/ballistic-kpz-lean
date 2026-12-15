module

public import KPZ.RealMotion.Master
public import KPZ.Comparison.Motion.Region

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

theorem region_all (hq : Cone q) (hq' : 1/2 ≤ q)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hA : 1 ≤ A) :
    ∃ C p H : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ 1 ≤ H ∧ ∀ n : ℝ≥0, 1 ≤ n →
      ∀ r : ℝ, 1 ≤ r → Except process (C*exp (-r))
        (fun ρ => Region q ε A C p H Set.univ n r (slab n ρ)) := by
  obtain ⟨C,p,hC,hp,h₀⟩ := master_all hq he (by linarith)
  have hc := zero_lt_one.trans_le hC
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨H,hH,h₁⟩ := localizes Range.estimates hq hq' he' hc hp' hA
  have hh := zero_lt_one.trans_le hH
  have hb : 1 ≤ 3+H+p := by linarith
  let D := C*(3+H+p)^p
  have hD : C ≤ D := le_mul_of_one_le_right hc.le (one_le_rpow hb hp'.le)
  have hD' : C*(3+H+p) ≤ D :=
    mul_le_mul_of_nonneg_left (by simpa using rpow_le_rpow_of_exponent_le hb hp) hc.le
  refine ⟨D,p,H,hC.trans hD,hp,hH,?_⟩
  intro n hn r hr
  apply ((h₀ n hn r hr).mono (mul_le_mul_of_nonneg_right hD (exp_pos _).le)).eventually
  filter_upwards [sound_paths n] with ρ hs hm
  refine ⟨hn,hr,hC.trans hD,hp,hH,hs.coherent _,h₁ hn hr hm,?_⟩
  intro e f j k h₂ h₃
  apply (regional h₂ (zero_lt_one.trans_le hn) hr hh.le hp'.le hm h₃).mono _ le_rfl
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hD' (zero_le_one.trans (hr.trans (bracket_ge _ _ _)))

end
end KPZ.RealMotion
