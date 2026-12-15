module

public import KPZ.Response.AnnulusUpper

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

variable {g : Ratio} {r : ℝ≥0} {x i j k : ℤ} {C p B D Y t E L a b : ℝ} {S : Set ℝ}
    {y : Input} {Z : Zone} {w : List Move}

theorem Zone.Lower.diameter (h : Z.Lower B E y) (hn : 1 ≤ Z.n) (hy : Sampled Z.S y)
    (hL : 1 ≤ L) (hl : Radial (1/2) L)
    (hs : Z.Span a b) (hi : distanceAt Z.n Z.c i ≤ B) (hj : distanceAt Z.n Z.c j ≤ B)
    (hw : Segment (read y a b) i w) (he : endpoint i w = j)
    (hc : -earned a b w ≤ D*beta Z.n) (hv : visits i w k) :
    distanceAt Z.n Z.c k ≤ B+L*(1+4*E+2*D) := by
  obtain ⟨f,u,rfl,rfl⟩ := hv
  obtain ⟨d,hd,ha,hb,hf,hu⟩ := hy.cut hs.left hs.right hs.time.le hw
  have h₁ := h hs.left hd hs.start ha (hb.trans hs.stop) (.inl hi) hf rfl
  have h₂ := h hd hs.right (hs.start.trans ha) hb hs.stop (.inr hj) hu
    (by rwa [endpoint_append] at he)
  have h₃ := cone_half.bill_nonneg Z.n.coe_nonneg ((j:ℝ)-endpoint i f)
  rw [earned_append a d b] at hc
  have h₄ : bill (1/2) Z.n ((endpoint i f:ℝ)-i) / beta Z.n ≤ 4*E+2*D :=
    (div_le_iff₀ (beta_pos _)).mpr (by linarith only [hc,h₁,h₂,h₃])
  have h₅ := (hl Z.n hn ((endpoint i f:ℝ)-i)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right h₄ 1) (zero_le_one.trans hL))
  have ht := spatialWidth_pos (zero_lt_one.trans_le hn)
  have h₆ := div_le_div_of_nonneg_right (abs_sub_le (endpoint i f:ℝ) i Z.c) ht.le
  rw [add_div] at h₆
  unfold distanceAt at hi ⊢
  linarith only [h₅,h₆,hi]

theorem Ratio.outer_bounds (g : Ratio) (hr : 0 < r) :
    beta (g.K*(g.K*r)) ≤ (g.K:ℝ)^2*beta r ∧
    spatialWidth (g.K*(g.K*r)) ≤ (g.K:ℝ)^2*spatialWidth r := by
  have h₁ := g.upper hr
  have h₂ := g.upper (hr.trans_le (g.le r))
  rw [sq,mul_assoc,mul_assoc]
  exact ⟨h₂.1.trans (mul_le_mul_of_nonneg_left h₁.1 (Nat.cast_nonneg _)),
    h₂.2.trans (mul_le_mul_of_nonneg_left h₁.2 (Nat.cast_nonneg _))⟩

theorem Ratio.outer_distance (g : Ratio) (hr : 0 < r) (hB : 0 ≤ B)
    (hi : distanceAt (g.K*(g.K*r)) x i ≤ B) :
    distanceAt r x i ≤ B*(g.K:ℝ)^2 := by
  rw [distanceAt,div_le_iff₀ (spatialWidth_pos hr),mul_assoc]
  exact ((div_le_iff₀ (spatialWidth_pos (hr.trans_le (g.total r)))).mp hi).trans
    (mul_le_mul_of_nonneg_left (g.outer_bounds hr).2 hB)

def Zone.Passage (Z : Zone) (r : ℝ≥0) (B D : ℝ) (y : Input) :=
  ∀ ⦃a b⦄, Z.Span a b → (r:ℝ) ≤ b-a → ∀ ⦃i j⦄,
    distanceAt r Z.c i ≤ B → distanceAt r Z.c j ≤ B →
    passageScore i j (read y a b) ≠ ⊥ ∧ Q0 (duration a b) i j (read y a b) ≤ D*beta r ∧
    ∀ ⦃w⦄, Segment (read y a b) i w → endpoint i w = j →
      -earned a b w ≤ Q0 (duration a b) i j (read y a b) + beta r →
      ∀ ⦃k⦄, visits i w k → distanceAt r Z.c k ≤ D

theorem Ratio.passage (g : Ratio) (hC : 1 ≤ C) (hp : 1 ≤ p) (hY : 1 ≤ Y) (hB : 1 ≤ B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ {S : Set ℝ} {t : ℝ} {x : ℤ} {y : Input},
      (g.zone S r t x).Control g.ε C p Y y → Sampled S y → (g.zone S r t x).Passage r B M y := by
  obtain ⟨D,hD,hd⟩ := g.near_upper p hC hY hB
  obtain ⟨E,hE,he⟩ := Zone.lower (g.step.small.trans (by norm_num)) hC hp hY (zero_le_one.trans hB)
  obtain ⟨L,hL,hl⟩ := cone_half.distance Range.estimates.window
  let F := B+L*(1+4*E+2*(D+1))
  have hf : 0 ≤ F := by unfold F; positivity
  let M := max 1 (max (D*(g.K:ℝ)^2) (F*(g.K:ℝ)^2))
  refine ⟨M,le_max_left _ _,?_⟩
  filter_upwards [hd,eventually_ge_atTop 1] with r hu hr S t x y h hy a b hs ht i j hi hj
  obtain ⟨h₁,h₂⟩ := hu h hs ht hi hj
  have hr' := zero_lt_one.trans_le hr
  have h₃ : 1 ≤ g.K*(g.K*r) := hr.trans (g.total r)
  refine ⟨h₁,h₂.trans ?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_left (g.outer_bounds hr').1 (zero_le_one.trans hD))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (beta_pos _).le
  intro w hw hw' hc k hk
  have h₄ := he h₃ (g.horizon _ _ _ _) h hy
  have h₅ : -earned a b w ≤ (D+1)*beta (g.K*(g.K*r)) := by
    simp only [zone] at h₂
    linarith only [hc,h₂,beta_mono hr' (g.total r)]
  have h₆ := h₄.diameter h₃ hy hL hl hs
    ((distanceAt_mono hr' (g.total r) x i).trans hi)
    ((distanceAt_mono hr' (g.total r) x j).trans hj) hw hw' h₅ hk
  exact (g.outer_distance hr' hf h₆).trans ((le_max_right _ _).trans (le_max_right _ _))

end Annulus

end Coordinates

end Response

end
end KPZ
