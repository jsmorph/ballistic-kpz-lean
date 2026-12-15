module

public import KPZ.RealMotion.Clocks

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

open BoxBounds (timeline)
open Set

def cuts (n : ℝ≥0) : Set ℝ := insert (n:ℝ) (range ((↑) : ℚ → ℝ))

theorem countable_cuts (n : ℝ≥0) : (cuts n).Countable :=
  (countable_range _).insert _

private theorem round_right (hd : d ≤ n) (he : d < e) :
    ∃ d' ∈ cuts n, d ≤ d' ∧ d' < e ∧ d' ≤ n := by
  rcases hd.eq_or_lt with rfl|h
  · exact ⟨_,mem_insert _ _,le_rfl,he,le_rfl⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min he h)
  exact ⟨_,mem_insert_of_mem _ ⟨q,rfl⟩,hq.le,(lt_min_iff.mp hq').1,(lt_min_iff.mp hq').2.le⟩

variable {w : ℝ → Slice}

private theorem settled (hw : ClockPath.Regular w) (n : ℝ≥0) (a : ℝ) (B : Box) :
    ∃ e : ℝ, a < e ∧ ∀ x ∈ Ico a e, w (n+x) B = w (n+a) B := by
  obtain ⟨v,hv,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hw.right ((n:ℝ)+a) B)
  change (n:ℝ)+a < v at hv
  refine ⟨v-n,by linarith,?_⟩
  rintro x ⟨hx,hx'⟩
  rcases hx.eq_or_lt with rfl|h
  · rfl
  exact hs (show (n:ℝ)+x ∈ Ioo ((n:ℝ)+a) v from ⟨by linarith,by linarith⟩)

theorem rounded (hw : Sound w) (n : ℝ≥0) (i : ℤ) (ha : a < d) (hd : d ≤ n)
    (hu : 0 < u) :
    ∃ a' ∈ cuts n, ∃ d' ∈ cuts n, a ≤ a' ∧ a' < d' ∧ d' ≤ n ∧
      d-a-u ≤ d'-a' ∧ d'-a' ≤ d-a ∧ ∀ o : ℤ,
        passageScore i o (timeline w n (a',d')) = passageScore i o (timeline w n (a,d)) := by
  obtain ⟨L,hL⟩ := hw.depth ((n:ℝ)+n)
  let B := window 0 (2*i.natAbs+L)
  obtain ⟨s,hs,h₁⟩ := settled hw.toRegular n a B
  obtain ⟨t,ht,h₂⟩ := settled hw.toRegular n d B
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (lt_min hs ha) (lt_add_of_pos_right a hu))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hq'
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₃
  obtain ⟨d',h₇,h₈,h₉,h₁₀⟩ := round_right hd
    (lt_min ht (lt_add_of_pos_right d (sub_pos.mpr hq)))
  obtain ⟨h₁₁,h₁₂⟩ := lt_min_iff.mp h₉
  refine ⟨q,mem_insert_of_mem _ ⟨q,rfl⟩,d',h₇,hq.le,h₆.trans_le h₈,h₁₀,
    by linarith,by linarith,fun o => ?_⟩
  have he (x y : ℝ) (hx : x < y) (hy : y ≤ n) :
      passageScore i o (timeline w n (x,y)) =
        passageScore i o (Response.Marks.slab (timeline w n (x,y) B)) :=
    (tame_read hw.toRegular hL (add_le_add_right hx.le n) (add_le_add_right hy n)).score_local
      le_rfl _
  rw [he _ _ (h₆.trans_le h₈) h₁₀,he _ _ ha hd]
  simp only [timeline,BoxBounds.read,h₁ _ ⟨hq.le,h₅⟩,h₂ _ ⟨h₈,h₁₁⟩]

end
end KPZ.RealMotion
