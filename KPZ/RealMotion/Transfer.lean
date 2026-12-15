module

public import KPZ.RealMotion.Rounded

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {s : ℝ≥0} {ξ : Slice}

def constant (C p : ℝ) := 4*C + C*(2:ℝ)^p + speed

theorem constant_ge (hC : 1 ≤ C) (p : ℝ) : C ≤ constant C p := by
  unfold constant
  linarith [speed_pos,show 0 < C*(2:ℝ)^p by positivity]

private theorem error (hC : 1 ≤ C) (hp : 1 ≤ p) (hR : 1 ≤ R) (ht : t ≤ s) :
    C*(2*R)^p*beta (max 1 t) + speed ≤ constant C p*R^p*beta (max 1 s) := by
  have hv : beta (max 1 t) ≤ beta (max 1 s) :=
    beta_mono (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl ht)
  have hs : speed ≤ speed * (R^p*beta (max 1 s)) :=
    le_mul_of_one_le_right speed_pos.le (one_le_mul_of_one_le_of_one_le
      (one_le_rpow hR (zero_le_one.trans hp)) (beta_one_le _))
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans hR),constant]
  have hb := beta_pos (max 1 s)
  linarith only [hs,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ C*((2:ℝ)^p*R^p)),
    show 0 < C*R^p*beta (max 1 s) by positivity]

theorem transfer (hm : Margins q ε v η M) (hC : 1 ≤ C) (hp : 1 ≤ p) (hR : 1 ≤ R)
    (ht : 0 < (t:ℝ)) (hu : 0 < u) (hu' : u ≤ 1) (hs : M*u ≤ s)
    (hts : t ≤ s) (hst : (s:ℝ)-u ≤ t) (he : passageScore i o ξ = passageScore i o ω)
    (hh : Estimate v η t (C*(2*R)) (C*(2*R)^p*beta (max 1 t)) i o ξ) :
    Estimate q ε s (constant C p*R) (constant C p*R^p*beta (max 1 s)) i o ω := by
  have hts' : (t:ℝ) ≤ s := hts
  have hs' := ht.trans_le hts'
  have hQ : Q0 t i o ξ ≤ Q0 s i o ω ∧ Q0 s i o ω ≤ Q0 t i o ξ + speed := by
    unfold Q0 score0
    rw [he]
    constructor <;> linarith only [speed_pos,mul_le_mul_of_nonneg_left hts' speed_pos.le,
      mul_le_mul_of_nonneg_left hst speed_pos.le,mul_le_mul_of_nonneg_left hu' speed_pos.le]
  have hE := error hC hp hR hts
  constructor
  · intro hg
    have h₁ := hm.lower hs' hu hs le_rfl (by linarith) ((o:ℝ)-i)
    have h₂ := mul_le_mul_of_nonneg_left (hm.larger.bill_decreasing ht hts' ((o:ℝ)-i))
      (sub_nonneg.mpr hm.small)
    have h₃ := hh.lower (by rwa [he])
    linarith only [h₁,h₂,h₃,hQ.1,hE,speed_pos]
  · intro hz
    obtain ⟨_,ht',h₁⟩ := hm.upper hs' hu hs hts' (by linarith) _ hz
    linarith only [hh.upper ht',h₁,hQ.2,hE]
  · intro hz hL
    obtain ⟨h₁,ht',_⟩ := hm.upper hs' hu hs hts' (by linarith) _ hz
    have h₂ : 4*C ≤ constant C p := by
      unfold constant
      linarith only [speed_pos,show 0 < C*(2:ℝ)^p by positivity]
    rw [← he]
    apply hh.truePath ht'
    linarith only [h₁,hL,mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans hR)]

end
end KPZ.RealMotion
