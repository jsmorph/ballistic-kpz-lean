module

public import KPZ.ShortRows.Weights

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Comparison.Endpoint Comparison.Shape Comparison.Motion
open Response Response.Coordinates Response.Coordinates.Band Response.Coordinates.Annulus

variable {p B C E m R D Y : ℝ} {s r t : ℝ≥0} {i j : ℤ}
variable {u v a b : ℝ} {S : Set ℝ} {y : Input} {Z : Zone}

theorem estimate_panels (hC : 1 ≤ C) (hp : 1 ≤ p) (hD : 1 ≤ D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ⦃Z : Zone⦄ ⦃s : ℝ≥0⦄ ⦃Y m : ℝ⦄ ⦃y : Input⦄, 1 ≤ s → s ≤ Z.n →
    log (2+(Z.n:ℝ)/s) ≤ Y → 1 ≤ Y → Z.Control (1/2) C p Y y →
    ∀ ⦃a b⦄, Z.Span a b → 1 ≤ m → b-a ≤ m*s → ∀ ⦃i j⦄,
    distanceAt Z.n Z.c i ≤ D ∨ distanceAt Z.n Z.c j ≤ D →
    ∃ L, ((s:ℝ)/4 ≤ b-a → L ≤ K*Y) ∧
      Estimate (1/2) (1/2) (duration a b) L (m*(K*Y^p*beta s)) i j (read y a b) := by
  obtain ⟨E,hE,he⟩ := error_panels hp
  let K := max 1 (max (C*(3+D+0)*8) (C*(3+D+0)^p*E))
  have h₁ : C*(3+D+0)*8 ≤ K := le_max_of_le_right (le_max_left _ _)
  have h₂ : C*(3+D+0)^p*E ≤ K := le_max_of_le_right (le_max_right _ _)
  refine ⟨K,le_max_left _ _,?_⟩
  intro Z s Y m y hs hr hY hY' h a b ht hm hu i j hd
  have hs' := zero_lt_one.trans_le hs
  have hr' := hs'.trans_le hr
  have hY₀ := zero_lt_one.trans_le hY'
  have hD₀ := zero_le_one.trans hD
  have hc := zero_lt_one.trans_le hC
  let t := spanScale a b
  have ht' : 1 ≤ t := spanScale_one _ _
  have h₃ := h ht i j _ (hd.imp (fun hi => Zone.weight_near hr' hD₀ hY' hi a b)
    (fun hj => Zone.weight_near hr' hD₀ hY' hj a b))
  have h₄ : (t:ℝ) ≤ m*s := by
    rw [show t = max 1 (duration a b) from rfl,NNReal.coe_max,NNReal.coe_one,span ht.time.le]
    exact max_le (one_le_mul_of_one_le_of_one_le hm (by exact_mod_cast hs)) hu
  refine ⟨_,?_,h₃.mono le_rfl ?_⟩
  · intro hh
    have h₅ : b-a ≤ (t:ℝ) := by
      rw [← span ht.time.le]
      exact NNReal.coe_le_coe.mpr (le_max_right _ _)
    have h₆ := bracket_panel hs' (zero_lt_one.trans_le ht') (hh.trans h₅) hY hY'
    linarith only [mul_le_mul_of_nonneg_left h₆ (show 0 ≤ C*(3+D+0) by positivity),
      mul_le_mul_of_nonneg_right h₁ hY₀.le]
  · have h₅ := he hs ht' hm h₄ hY hY'
    have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ C*(3+D+0)^p by positivity)
    unfold costScale at h₆
    have hm₀ := zero_lt_one.trans_le hm
    have hb := beta_pos s
    rw [mul_rpow (by positivity) ((zero_le_one.trans hY').trans (bracket_ge _ _ _))]
    linarith only [h₆,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ m*Y^p*beta s by positivity)]

def Prices (Z : Zone) (s : ℝ≥0) (D B E : ℝ) (y : Input) :=
  (∀ ⦃a b⦄, a ∈ Z.S → b ∈ Z.S → Z.u ≤ a → a ≤ b → b ≤ Z.v →
    ∀ ⦃m : ℝ⦄, 1 ≤ m → b-a ≤ m*s → ∀ ⦃i j w⦄,
      distanceAt Z.n Z.c i ≤ D ∨ distanceAt Z.n Z.c j ≤ D →
      Segment (read y a b) i w → endpoint i w = j →
      earned a b w + price s*|(j:ℝ)-i| ≤ m*E) ∧
  ∀ ⦃a b⦄, Z.Span a b → (s:ℝ)/4 ≤ b-a → b-a ≤ s → ∀ ⦃i j : ℤ⦄,
    distanceAt Z.n Z.c i ≤ D ∨ distanceAt Z.n Z.c j ≤ D →
    |(j:ℝ)-i| ≤ B*spatialWidth s →
    ∃ w, Segment (read y a b) i w ∧ endpoint i w = j ∧ -E ≤ earned a b w


theorem priced (hD : 1 ≤ D) (hB : 1 ≤ B) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ (Z : Zone) (Y : ℝ),
    Z.S.Countable → s ≤ Z.n → Z.v-Z.u ≤ Z.n → log (2+(Z.n:ℝ)/s) ≤ Y → 1 ≤ Y →
    C*Y ≤ s → Except law (C*exp (-Y))
      (fun y => Sampled Z.S y → Prices Z s D B (C*Y^p*beta s) y) := by
  obtain ⟨c,p,hc,hp,h⟩ := Zone.controls (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨K,hK,he⟩ := estimate_panels hc hp hD
  obtain ⟨M,hM,hm⟩ := local_bill hB
  let C := c+4*K+2*M+1
  have hC : c ≤ C := by unfold C; linarith
  have hC' : K+1 ≤ C := by unfold C; linarith
  have h₁ : K+2*M ≤ C := by unfold C; linarith
  have h₂ : 4*K ≤ C := by unfold C; linarith
  refine ⟨C,p,hc.trans hC,hp,?_⟩
  filter_upwards [hm,linear_price,eventually_ge_atTop 1] with s hg hl hs Z Y hS hr ht hY hY' hu
  have hy₀ := zero_lt_one.trans_le hY'
  have h₄ := beta_pos s
  have h₅ : 1 ≤ Y^p := one_le_rpow hY' (zero_le_one.trans hp)
  have hs' := NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)
  refine ((h Z hS (hs.trans hr) ht Y hY').mono
    (mul_le_mul_of_nonneg_right hC (exp_pos _).le)).imp ?_
  intro y hc' hy
  constructor
  · intro a b ha hb hu' hab hv m hm hlen i j w hd hw hj
    have hm' := zero_lt_one.trans_le hm
    rcases hab.eq_or_lt with rfl|hab
    · obtain ⟨T,hT⟩ := hw.exists
      rw [hy.mesh.empty ha] at hT
      cases hT
      have := zero_lt_one.trans_le (hc.trans hC)
      simp [← hj,earned,score,endpoint]
      positivity
    have h₆ : Z.Span a b := Zone.Span.mk ha hb hu' hab hv
    obtain ⟨L,_,hh⟩ := he hs hr hY hY' hc' h₆ hm hlen hd
    obtain ⟨hi,hj'⟩ := hy.cost ha hb hab.le hw hj
    have h₇ := hh.lower hi
    rw [span hab.le] at h₇
    have h₈ := hl _ (sub_pos.mpr hab) m hm hlen ((j:ℝ)-i)
    linarith only [h₇,hj',h₈,mul_le_mul_of_nonneg_right hC'
      (show 0 ≤ m*Y^p*beta s by positivity),
      mul_le_mul_of_nonneg_right h₅ (show 0 ≤ m*beta s by positivity)]
  · intro a b ht' ha hb i j hd hdist
    have h₆ : b-a ≤ 1*(s:ℝ) := by simpa using hb
    obtain ⟨L,hL,hh⟩ := he hs hr hY hY' hc' ht' le_rfl h₆ hd
    have hs₁ : (s:ℝ)/4 ≤ duration a b := by rwa [span ht'.time.le]
    obtain ⟨hi,hj⟩ := hg i j _ hs₁ hdist
    have h₇ : L ≤ duration a b := (hL ha).trans (le_trans (by
      linarith only [mul_le_mul_of_nonneg_right h₂ hy₀.le,hu]) hs₁)
    obtain ⟨w,hw,hj',h₈⟩ := hy.best ht'.left ht'.right ht'.time.le (hh.truePath hi h₇)
    refine ⟨w,hw,hj',?_⟩
    linarith only [hh.upper hi,hj,h₈,mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ Y^p*beta s by positivity),mul_le_mul_of_nonneg_right h₅
      (show 0 ≤ M*beta s by positivity),mul_pos hM h₄]

end
end KPZ.ShortRows
