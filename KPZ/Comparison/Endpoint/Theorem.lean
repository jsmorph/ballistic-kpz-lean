module

public import KPZ.Comparison.Endpoint.Junction

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {h v S T' : ℝ≥0} {a' R L : ℝ} {x' : ℤ} {ρ : Timeline}
  {d d' : ℝ} {y' : ℤ}

theorem Hypotheses.increments (hh : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ r : ℝ, 1 ≤ r → ∀ h : ℝ≥0, 1 ≤ h →
      ∀ a d a' d' : ℝ, a < d → a' < d' → |a-a'| ≤ h → |d-d'| ≤ h →
      ∀ x y x' y' : ℤ, OnScale D a d x y → OnScale D a' d' x' y' →
        |(x:ℝ)-x'| ≤ spatialWidth h → |(y:ℝ)-y'| ≤ spatialWidth h →
        process.real {ρ | C*beta h*r^p < |passage a d x y ρ - passage a' d' x' y' ρ|} ≤
          C*exp (-r) := by
  obtain ⟨A,q,hA,hq,hs⟩ := hh.single hD
  obtain ⟨B,p,hB,_,hi⟩ := hh.either (by linarith : 1 ≤ 2*D+1)
  let C := max (4*A) B
  let P := max q p
  have h₁ : 4*A ≤ C := le_max_left _ _
  have h₂ : B ≤ C := le_max_right _ _
  have h₃ : q ≤ P := le_max_left _ _
  have h₄ : p ≤ P := le_max_right _ _
  refine ⟨2*C,P,by have := hB.trans_le h₂; positivity,hq.trans_le h₃,?_⟩
  intro r hr h ht a d a' d' ha ha' hu hv x y x' y' hx hy hx' hy'
  have ht₀ := zero_lt_one.trans_le ht
  have hw : Except process (2*C*exp (-r)) (PairBound a d x y a' d' x' y' (2*C*r^P*beta h)) := by
    by_cases hl : 2*h ≤ duration a d
    · obtain ⟨ha'',hz⟩ := hx.mix ha hu ht₀ hl hx' hD
      have hd : D ≤ 2*D+1 := by linarith
      have he := (spatialWidth_pos ht₀).le
      have hf := hi r hr h ht a d a' d ha ha'' hu (by simp)
        x y x' y (hx.mono ha hd) hz hx' (by simpa) (Or.inr ⟨rfl,rfl⟩)
      have hg := hi r hr h ht a' d a' d' ha'' ha' (by simp) hv
        x' y x' y' hz (hy.mono ha' hd) (by simpa) hy' (Or.inl ⟨rfl,rfl⟩)
      apply ((hf.and hg).mono (show B*exp (-r)+B*exp (-r) ≤ 2*C*exp (-r)
        by linarith only [mul_le_mul_of_nonneg_right h₂ (exp_pos (-r)).le])).imp
      rintro ρ ⟨h₅,h₆⟩
      apply (h₅.transfer h₆).mono
      linarith only [mul_le_mul_of_nonneg_right (power_mono hr hB.le h₂ h₄) (beta_pos h).le]
    obtain ⟨hf,hg⟩ := adjacent_short ha ha' hl hu hv
    have hb : A ≤ C := by linarith
    apply (((hs r hr a d x y hx).and (hs r hr a' d' x' y' hy)).mono
      (show A*exp (-r)+A*exp (-r) ≤ 2*C*exp (-r)
        by linarith only [mul_le_mul_of_nonneg_right hb (exp_pos (-r)).le])).imp
    rintro ρ ⟨h₅,h₆⟩
    unfold PairBound
    linarith only [abs_sub (passage a d x y ρ) (passage a' d' x' y' ρ),
      shorter_point ha ht₀ hf hr hA h₁ h₃ h₅,shorter_point ha' ht₀ hg hr hA h₁ h₃ h₆]
  simpa only [Except,PairBound,not_le,mul_right_comm (2*C) (r^P)] using hw

end
end KPZ.Comparison.Endpoint
