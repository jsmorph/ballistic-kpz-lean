module

public import KPZ.Comparison.Motion.Control

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}

theorem compare_width (hn : 0 < n) (ht : 0 < t) (hA : 1 ≤ A) (h : (n:ℝ) ≤ A*t) :
    spatialWidth n ≤ A*spatialWidth t := by
  have hw := spatialWidth_pos ht
  rcases le_total n t with h₁|h₁
  · exact (spatialWidth_mono hn h₁).trans (le_mul_of_one_le_left hw.le hA)
  have h₂ := (div_le_div_iff₀ (NNReal.coe_pos.mpr hn) (spatialWidth_pos hn)).mp
    (spatialWidth_ratio ht h₁).1
  apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr ht)
  linarith only [h₂,mul_le_mul_of_nonneg_right h hw.le]

structure Compact (S : Set ℝ) (n : ℝ≥0) (A a d : ℝ) (i o : ℤ) : Prop extends Slab S n a d where
  long : (n:ℝ) ≤ A*(d-a)
  leftSite : Near n A i
  rightSite : Near n A o

theorem Compact.width (h : Compact S n A a d i o) (hA : 1 ≤ A) (hn : 0 < n) :
    |(o:ℝ)-i| ≤ (A+A)*A*spatialWidth (duration a d) := by
  have hw := compare_width hn h.duration_pos hA (by rw [span h.time.le]; exact h.long)
  rw [mul_assoc]
  exact (h.leftSite.diff h.rightSite).trans (mul_le_mul_of_nonneg_left hw (by linarith))

theorem compact (h : Endpoint.Hypotheses) (hq : Cone q) (hq' : 1/2 ≤ q) (he : ε ≤ 1)
    (hC : 0 < C) (hp : 0 < p) (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline} {a d : ℝ} {i o : ℤ},
      1 ≤ n → 1 ≤ r → Master q ε C p S n r ρ → Compact S n A a d i o →
        |passage a d i o ρ| ≤ B*r^p*beta n := by
  obtain ⟨D,hD,hd⟩ := control (q := q) (ε := ε) h.growth hC hp
    (zero_le_one.trans hA) (le_refl (0:ℝ))
  have h₀ := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ A+A) hA
  obtain ⟨B,G,hB,_,hb⟩ := estimate_upper h.window h.angle hq' he h₀ (le_refl (0:ℝ))
  refine ⟨2*B+D,by positivity,?_⟩
  intro S n r ρ a d i o hn hr hh hc
  have hn' := zero_lt_one.trans_le hn
  have ht := hc.duration_pos
  have hβ := beta_pos n
  have hr' := zero_lt_one.trans_le hr
  have hE : 0 ≤ D*r^p*beta n := by positivity
  obtain ⟨L,he'⟩ := hd hn hr hh hc.toSlab i o (Or.inl (by simpa using hc.leftSite))
  have h₁ := hb _ ht 1 le_rfl i o _ _ _ hE (by simpa using hc.width hA hn') he'
  rw [one_rpow,mul_one] at h₁
  have h₂ := beta_twice hn' ht ((le_max_right 1 (duration a d)).trans (hc.toSlab.bound hn))
  unfold passage
  rw [abs_le]
  have h₃ := le_mul_of_one_le_left hβ.le (one_le_rpow hr hp.le)
  constructor
  · linarith only [estimate_floor hq he hE he',mul_pos hB hβ,
      mul_le_mul_of_nonneg_left h₃ hB.le]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hB.le,mul_le_mul_of_nonneg_left h₃ hB.le]

end
end KPZ.Comparison.Motion
