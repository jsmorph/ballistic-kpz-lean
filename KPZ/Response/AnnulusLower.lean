module

public import KPZ.Response.AnnulusWalk

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open Band

namespace Zone

variable {Z : Zone} {S : Set ℝ} {y : Input} {a b ε C p Y B L E : ℝ} {i j : ℤ} {w : List Move}

theorem Span.length (hs : Z.Span a b) (h : Z.v-Z.u ≤ Z.n) : b-a ≤ Z.n := by
  linarith only [hs.start,hs.stop,h]

theorem Span.scale (hs : Z.Span a b) (h : Z.v-Z.u ≤ Z.n) (hn : 1 ≤ Z.n) :
    spanScale a b ≤ Z.n := by
  refine max_le hn ?_
  rw [← NNReal.coe_le_coe,span hs.time.le]
  exact hs.length h

def Lower (Z : Zone) (B E : ℝ) (y : Input) :=
  ∀ ⦃a b⦄, a ∈ Z.S → b ∈ Z.S → Z.u ≤ a → a ≤ b → b ≤ Z.v →
    ∀ ⦃i j w⦄, distanceAt Z.n Z.c i ≤ B ∨ distanceAt Z.n Z.c j ≤ B →
      Segment (read y a b) i w → endpoint i w = j →
      earned a b w + bill (1/2) Z.n ((j:ℝ)-i)/2 ≤ E*beta Z.n

theorem weight_near (hn : 0 < Z.n) (hB : 0 ≤ B) (hY : 1 ≤ Y)
    (hi : distanceAt Z.n Z.c i ≤ B) (a b : ℝ) :
    Z.weightAt a b i Y ≤ (3+B+0)*bracket Z.n (spanScale a b) Y := by
  have he : Near Z.n (B*Y^(0:ℝ)) (i-Z.c) := by
    simpa [Near] using (div_le_iff₀ (spatialWidth_pos hn)).mp hi
  simpa [weightAt] using he.weight_le hn hB (le_refl 0) hY (spanScale a b)

theorem estimate_near (hC : 1 ≤ C) (hp : 1 ≤ p) (hY : 1 ≤ Y) (hB : 0 ≤ B) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {Z : Zone} {y : Input}, 1 ≤ Z.n → Z.v-Z.u ≤ Z.n →
      Z.Control ε C p Y y → ∀ ⦃a b⦄, Z.Span a b → ∀ ⦃i j⦄,
        distanceAt Z.n Z.c i ≤ B ∨ distanceAt Z.n Z.c j ≤ B →
        ∃ L, Estimate (1/2) ε (duration a b) L (E*beta Z.n) i j (read y a b) := by
  have hC' := zero_lt_one.trans_le hC
  have hY' := zero_lt_one.trans_le hY
  obtain ⟨D,hD,hd⟩ := cost_scale_bound beta_growth (zero_lt_one.trans_le hp)
  refine ⟨1+C*(3+B+0)^p*D*Y^p,le_add_of_nonneg_right (by positivity),?_⟩
  intro Z y hn hZ h a b hs i j h₁
  have hn' := zero_lt_one.trans_le hn
  have h₂ := h hs i j _ (h₁.imp (fun hi => weight_near hn' hB hY hi a b)
    (fun hj => weight_near hn' hB hY hj a b))
  have h₃ := hd _ _ hn (spanScale_one a b)
    ((hs.scale hZ hn).trans (le_mul_of_one_le_left hn'.le (by norm_num))) _ hY
  refine ⟨_,h₂.mono le_rfl ?_⟩
  rw [mul_rpow (by positivity) (hY'.le.trans (bracket_ge _ _ Y))]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ C*(3+B+0)^p)
  unfold costScale at h₄
  linarith only [h₄,beta_pos Z.n]

theorem cost_estimate (hy : Sampled Z.S y) (hZ : Z.v-Z.u ≤ Z.n) (hs : Z.Span a b)
    (he : ε ≤ 1/2) (h : Estimate (1/2) ε (duration a b) L E i j (read y a b))
    (hw : Segment (read y a b) i w) (hj : endpoint i w = j) :
    earned a b w + bill (1/2) Z.n ((j:ℝ)-i)/2 ≤ E := by
  obtain ⟨h₁,h₂⟩ := hy.cost hs.left hs.right hs.time.le hw hj
  have h₃ := h.lower h₁
  rw [span hs.time.le] at h₃
  have h₄ := cone_half.bill_decreasing (sub_pos.mpr hs.time) (hs.length hZ) ((j:ℝ)-i)
  have h₅ := mul_le_mul_of_nonneg_right he
    (cone_half.bill_nonneg (sub_nonneg.mpr hs.time.le) ((j:ℝ)-i))
  linarith only [h₂,h₃,h₄,h₅]

theorem lower (he : ε ≤ 1/2) (hC : 1 ≤ C) (hp : 1 ≤ p) (hY : 1 ≤ Y) (hB : 0 ≤ B) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {Z : Zone} {y : Input}, 1 ≤ Z.n → Z.v-Z.u ≤ Z.n →
      Z.Control ε C p Y y → Sampled Z.S y → Z.Lower B E y := by
  obtain ⟨E,hE,hh⟩ := estimate_near (ε := ε) hC hp hY hB
  refine ⟨E,hE,?_⟩
  intro Z y hn hZ h hy a b ha hb hu hab hv i j w hi hw hj
  rcases hab.eq_or_lt with rfl|hab
  · obtain ⟨D,hD⟩ := hw.exists
    rw [hy.mesh.empty ha] at hD
    cases hD
    simp [← hj,earned,score,endpoint]
    rw [← one_div,cone_half.bill_zero,zero_div]
    exact mul_nonneg (zero_le_one.trans hE) (beta_pos _).le
  have hs : Z.Span a b := ⟨ha,hb,hu,hab,hv⟩
  obtain ⟨L,hL⟩ := hh hn hZ h hs hi
  exact cost_estimate hy hZ hs he hL hw hj

end Zone

end Annulus

end Coordinates

end Response

end
end KPZ
