module

public import KPZ.Modulus.Probability

@[expose] public section

namespace KPZ.Modulus

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set

variable {F : Passage} {ν : FieldLaw} {τ σ : Time}
  {a b c d e f g p q r s t u v x x' y y' z α β ε η : ℝ}
  {A B C D H K L M N Q R T U X Y Z : ℝ} {i j n m : ℕ}

def Endpoints (s t : ℝ) (hst : s < t) (M d B : ℝ) (F : Passage) : Prop :=
  ∀ x x' y : ℝ, |x| ≤ M → |x'| ≤ M → |y| ≤ M → |x-x'| ≤ d →
    |fieldAt F s t hst x y - fieldAt F s t hst x' y| ≤ B ∧
    |fieldAt F s t hst y x - fieldAt F s t hst y x'| ≤ B

/-- At a fixed pair of cuts, both endpoints have a square-root modulus
on compact sets away from coincident times, up to logarithmic factors. -/
theorem endpoints (hl : Laws.Limit ν) (hs : QuadraticShape ν) (σ τ : Time) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
      ∀ s t : ℝ, ∀ hst : s < t, σ.val ≤ t-s → t-s ≤ τ.val →
        ∀ M u d : ℝ, 2 ≤ M → 1 ≤ u → 0 < d → d ≤ 1 →
          Except (ν : Measure Passage) (C*exp (-u))
            (Endpoints s t hst M d (C*√d*(M+u+log (1/d))^p)) := by
  obtain ⟨C,p,hC,hp,h⟩ := first_at hl hs σ τ
  refine ⟨C+C,p,by linarith,hp,?_⟩
  intro s t hst ha hb M u d hM hu hd hd'
  have hv := (h (-t) (-s) (neg_lt_neg hst) (by linarith) (by linarith)
    M u d hM hu hd hd').pull hl.reversal
  rw [add_mul]
  apply ((h s t hst ha hb M u d hM hu hd hd').and hv).imp
  intro F hF x x' y hx hx' hy hxy
  have hX : 0 ≤ M+u+log (1/d) := add_nonneg (by linarith)
    (log_nonneg ((one_le_div hd).mpr hd'))
  have he : C*√d*(M+u+log (1/d))^p ≤ (C+C)*√d*(M+u+log (1/d))^p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
      (by positivity)
  refine ⟨(hF.1 _ _ _ hx hx' hy hxy).trans he,le_trans ?_ he⟩
  simpa only [Laws.reverseField,Laws.invert,fieldAt,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,neg_neg] using hF.2 _ _ _ hx hx' hy hxy

end
end KPZ.Modulus
