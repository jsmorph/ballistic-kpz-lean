module

public import KPZ.Response.ShellMotion

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

structure Compact (S : Set ℝ) (y : Input) (r : ℝ≥0) (B A C : ℝ) : Prop where
  one : 1 ≤ B
  le : B ≤ A
  large : A+1 ≤ C
  join : ∀ ⦃a b⦄, Wide S r a b → (r:ℝ)/32 ≤ b-a →
    ∀ ⦃i j⦄, NearZero r B i → NearZero r B j → Connect y r C a b i j (-A*beta r)
  range : Confined S y r (A+1) B C
  cap : ∀ ⦃a b⦄, Wide S r a b → ∀ ⦃i w⦄, Segment (read y a b) i w →
    NearZero r B i ∨ NearZero r B (endpoint i w) → earned a b w ≤ C*beta r

variable {d : ComparisonData} {r : ℝ≥0} {a b A B C u ε : ℝ} {S : Set ℝ} {y : Input}

theorem long_path (d : ComparisonData) (hB : 1 ≤ B) :
    ∃ A : ℝ, B ≤ A ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ {S y}, Test d S y r →
      ∀ ⦃a b⦄, Wide S r a b → (r:ℝ)/32 ≤ b-a →
      ∀ ⦃i j⦄, NearZero r B i → NearZero r B j →
      ∃ w, Segment (read y a b) i w ∧ endpoint i w = j ∧ -A*beta r ≤ earned a b w := by
  obtain ⟨L,hL,hl⟩ := compact_cost (zero_lt_one.trans_le hB)
    (show (0:ℝ) < 1/32 by norm_num)
  let E := d.budget B * 16^d.γ
  have h₀ := zero_le_one.trans hB
  have h₁ := d.budget_pos h₀
  have hE : 0 < E := by unfold E; positivity
  refine ⟨B+2*L+E,by linarith only [hL,hE],?_⟩
  filter_upwards [hl,beta_le E (show (0:ℝ) < 1/64 by norm_num)] with r h h' S y hy
    a b ha ht i j hi hj
  have hr := hy.large
  obtain ⟨h₂,h₃⟩ := h hi hj (by linarith only [ht] : 1/32*r ≤ b-a)
  obtain ⟨w,hw,he,h₄⟩ := (hy.bounds h₀).upper ha (by linarith only [hr,ht]) hi hj
    (u := 16) (by norm_num) (by linarith only [hr]) ha.span h₂
    (show E*beta r ≤ (b-a)/2 by linarith only [h',ht])
  refine ⟨w,hw,he,?_⟩
  have h₅ := mul_le_mul_of_nonneg_right d.small
    (cone_half.bill_nonneg (by linarith only [hr,ht] : 0 ≤ b-a) ((j:ℝ)-i))
  unfold E
  linarith only [h₃,h₄,h₅,mul_nonneg h₀ (beta_pos r).le]

theorem compact (hε : d.ε ≤ 1/2) (hB : 1 ≤ B) :
    ∃ A C : ℝ, B ≤ A ∧ A+1 ≤ C ∧ ∀ᶠ r : ℝ≥0 in atTop,
      ∀ {S y}, Test d S y r → Compact S y r B A C := by
  obtain ⟨A,hA,h⟩ := long_path d hB
  have h₀ := zero_le_one.trans hB
  have h₁ := h₀.trans hA
  obtain ⟨M,hM,hm⟩ := confined hε (show 0 ≤ A+1 by positivity) h₀
  let C := max (A+1) (max M (d.budget M*16^d.γ))
  have hC : A+1 ≤ C := le_max_left _ _
  have h₂ : M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : d.budget M*16^d.γ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,C,hA,hC,?_⟩
  filter_upwards [h] with r hu S y hy
  have hb := beta_pos r
  refine ⟨hB,hA,hC,?_,fun _ _ ha _ _ hw hi he => (hm hy ha hw hi he).mono hy.positive h₂,?_⟩
  · intro a b ha ht i j hi hj
    obtain ⟨w,hw,hj',he⟩ := hu hy ha ht hi hj
    exact ⟨w,hw,hj',he,(hm hy ha hw (.inl hi)
      (by linarith only [hb,he])).mono hy.positive h₂⟩
  intro a b ha i w hw hi
  rcases le_total (earned a b w) 0 with he|he
  · exact he.trans (mul_nonneg (zero_le_one.trans (hM.trans h₂)) hb.le)
  have h₄ := hm hy ha hw hi ((mul_nonpos_of_nonpos_of_nonneg (by linarith only [h₁]) hb.le).trans he)
  exact ((hy.bounds (zero_le_one.trans hM)).earned_le ha hw h₄
    (u := 16) (by norm_num) (by linarith only [hy.large]) ha.span).trans
      (mul_le_mul_of_nonneg_right h₃ hb.le)

end Shell

end Coordinates

end Response

end
end KPZ
