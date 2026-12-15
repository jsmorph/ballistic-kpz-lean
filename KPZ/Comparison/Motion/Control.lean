module

public import KPZ.Comparison.Motion.Truncation

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}

def Control (q ε D P B p : ℝ) (S : Set ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) :=
  ∀ {a d : ℝ}, Slab S n a d → ∀ i o : ℤ, Near n (D*r^P) i ∨ Near n (D*r^P) o →
    ∃ L, Estimate q ε (duration a d) L (B*r^p*beta n) i o (ρ (a,d))

theorem control (hg : BetaGrowth) (hC : 0 < C) (hp : 0 < p) (hD : 0 ≤ D) (hP : 0 ≤ P) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline},
      1 ≤ n → 1 ≤ r → Master q ε C p S n r ρ → Control q ε D P B p S n r ρ := by
  obtain ⟨A,hA,h⟩ := cost_scale_bound hg hp
  refine ⟨C*(3+D+P)^p*A,by positivity,?_⟩
  intro S n r ρ hn hr hh a d hs i o hi
  have h₁ := regional hs (zero_lt_one.trans_le hn) hr hD hP hh hi
  have h₂ := h n _ hn (spanScale_one a d) (hs.bound hn) r hr
  refine ⟨_,h₁.mono le_rfl ?_⟩
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring)

theorem cone_scale (hw : WindowTail) (hq : Cone q) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {n : ℝ≥0} {a d : ℝ}, 1 ≤ n → a < d → spanScale a d ≤ 2*n →
      ∀ z : ℝ, |z|/spatialWidth n*beta n ≤ A*(2*beta n+bill q (duration a d) z) := by
  obtain ⟨L,hL,h⟩ := hq.distance hw
  refine ⟨2*L,by linarith,?_⟩
  intro n a d hn ha hs z
  let t := spanScale a d
  have ht : 0 < t := spanScale_pos _ _
  have hn' := zero_lt_one.trans_le hn
  have hw' := mul_le_mul_of_nonneg_left (width_scale hn' ht hs) (abs_nonneg z)
  have h₁ : |z|/spatialWidth n*beta n ≤ 2*(|z|/spatialWidth t*beta t) := by
    simp only [div_eq_mul_inv] at hw' ⊢
    linarith only [hw']
  have h₂ := mul_le_mul_of_nonneg_right (h t (spanScale_one a d) z) (beta_pos t).le
  rw [mul_assoc L,add_mul,one_mul,div_mul_cancel₀ _ (beta_pos _).ne'] at h₂
  have h₃ := hq.bill_decreasing (NNReal.coe_pos.mpr (span_pos ha))
    (show (duration a d:ℝ) ≤ t from NNReal.coe_le_coe.mpr (le_max_right _ _)) z
  have h₄ := add_le_add (beta_twice hn' ht hs) h₃
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hL)]

theorem location (hw : WindowTail) (hg : BetaGrowth) (hq : Cone q) (he : ε ≤ 1/2)
    (hC : 0 < C) (hp : 0 < p) (hD : 0 ≤ D) (hP : 0 ≤ P) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline} {a d : ℝ} {i o : ℤ},
        1 ≤ n → 1 ≤ r → Master q ε C p S n r ρ → Slab S n a d →
        Near n (D*r^P) i → reaches false (ρ (a,d)) i o →
        |(o:ℝ)-i|/spatialWidth n*beta n ≤ A*passage a d i o ρ+B*r^p*beta n := by
  obtain ⟨A,hA,h⟩ := cone_scale hw hq
  obtain ⟨B,hB,hb⟩ := control (q := q) (ε := ε) hg hC hp hD hP
  have ha := zero_lt_one.trans_le hA
  refine ⟨2*A,2*A*(1+B),by positivity,by positivity,?_⟩
  intro S n r ρ a d i o hn hr hh hs hi hio
  obtain ⟨L,h₁⟩ := hb hn hr hh hs i o (.inl hi)
  have h₂ := h₁.lower hio
  change _ ≤ passage a d i o ρ + _ at h₂
  have h₃ := hq.bill_nonneg (duration a d).coe_nonneg ((o:ℝ)-i)
  have h₄ := h hn hs.time (hs.bound hn) ((o:ℝ)-i)
  have h₅ : bill q (duration a d) ((o:ℝ)-i) ≤ 2*(passage a d i o ρ+B*r^p*beta n) := by
    linarith only [h₂,mul_le_mul_of_nonneg_right he h₃]
  have h₆ := le_mul_of_one_le_left (beta_pos n).le (one_le_rpow hr hp.le)
  linarith only [h₄,mul_le_mul_of_nonneg_left h₅ ha.le,mul_le_mul_of_nonneg_left h₆ ha.le]

end
end KPZ.Comparison.Motion
