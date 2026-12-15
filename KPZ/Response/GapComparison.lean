module

public import KPZ.Response.GapRing

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

variable {e : Experiment κ} {p : Slices} {x y j : ℤ} {b : ℝ}

def comparison (e : Experiment κ) (b : ℝ) (p : Slices) (j : ℤ) : WithBot ℝ :=
  max (↑(e.G b (after j p))) (max (e.lossAt b p j (j-1)) (e.lossAt b p j (j+1)))

theorem neighbor_le_advance (e : Experiment κ) (h : Marked p) (b : ℝ)
    (hy : y = j-1 ∨ y = j+1) :
    max (e.candidate b y (after j p)) (e.lossAt b p j y) ≤ ↑(e.advanceGap b p j) := by
  rw [e.after_neighbor h b hy]
  exact max_le (e.move_neighbor h b hy)
    (e.candidate_le_before h b y (e.imageSite b p j))

theorem comparison_le (e : Experiment κ) (h : Marked p) (b : ℝ) (j : ℤ) :
    e.comparison b p j ≤ ↑(e.advanceGap b p j) := by
  have hl := e.neighbor_le_advance h b (j := j) (Or.inl rfl)
  have hr := e.neighbor_le_advance h b (j := j) (Or.inr rfl)
  apply max_le _ (max_le ((le_max_right _ _).trans hl) ((le_max_right _ _).trans hr))
  obtain ⟨x,_,hx⟩ := e.G_attained b (h.after j).left
  rw [← hx]
  by_cases h₀ : x = j
  · subst x
    exact e.after_source h b j
  by_cases h₁ : x = j-1 ∨ x = j+1
  · exact (le_max_left _ _).trans (e.neighbor_le_advance h b h₁)
  rw [candidate,e.offer_away h b (show x < j-1 ∨ j+1 < x by omega)]
  exact e.candidate_le_before h b x _

theorem neighbor_le_comparison (e : Experiment κ) (h : Marked p) (b : ℝ)
    (hy : y = j-1 ∨ y = j+1) :
    max ((e.offer b j p.1).payoff y (continuation p)) (e.candidate b y p) ≤
      e.comparison b p j := by
  rw [← e.after_neighbor h b hy]
  apply max_le ((e.le_G b (h.after j).left y).trans (le_max_left _ _))
  apply le_trans _ (le_max_right _ _)
  rcases hy with rfl|rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem other_le_comparison (e : Experiment κ) (h : Marked p) (b : ℝ) (hx : x ≠ j) :
    e.candidate b x p ≤ e.comparison b p j := by
  by_cases h₁ : x = j-1 ∨ x = j+1
  · exact (le_max_right _ _).trans (e.neighbor_le_comparison h b h₁)
  have hg := (e.le_G b (h.after j).left x).trans
    (le_max_left _ (max (e.lossAt b p j (j-1)) (e.lossAt b p j (j+1))))
  rw [candidate,e.offer_away h b (show x < j-1 ∨ j+1 < x by omega)] at hg
  exact hg

theorem source_le_comparison (e : Experiment κ) (h : Marked p) (b : ℝ) (j : ℤ) :
    e.candidate b j (before (e.imageSite b p j) p) ≤ e.comparison b p j := by
  let u := e.offer b j p.1
  let r := u.target j
  obtain ⟨z,⟨k,hk,he⟩,_⟩ := lastLink_exists h r r
  have hf : flatLevel r (before r p).2 = (k:ℝ) + flatLevel z p.2 := by
    simp [flatLevel,he]
  change u.value + ↑(flatLevel r (before r p).2) ≤ _
  rw [hf]
  unfold Link at hk
  rcases hk with ⟨hn,_⟩ | ⟨_,⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩⟩
  · exact (hn rfl).elim
  · have hg := e.le_G b (h.after j).left j
    rw [candidate,e.offer_at h,Offer.payoff_boost] at hg
    rw [Nat.cast_one]
    exact hg.trans (le_max_left _ _)
  · rw [Nat.cast_zero,zero_add]
    have hr : r-1 = u.target (j-1) := (u.target_sub _ _).symm
    rw [hr]
    exact (le_max_left _ _).trans (e.neighbor_le_comparison h b (j := j) (Or.inl rfl))
  · rw [Nat.cast_zero,zero_add]
    have hr : r+1 = u.target (j+1) := (u.target_add _ _).symm
    rw [hr]
    exact (le_max_left _ _).trans (e.neighbor_le_comparison h b (j := j) (Or.inr rfl))

theorem gap_comparison (he : e.Separated) (h : Marked p) (hj : (e.offer b j p.1).Active) :
    ↑(e.advanceGap b p j) = e.comparison b p j := by
  apply le_antisymm _ (e.comparison_le h b j)
  obtain ⟨x,hx,hg⟩ := e.G_attained b (h.before (e.imageSite b p j)).left
  rw [advanceGap,← hg]
  by_cases ex : x = j
  · subst x
    exact e.source_le_comparison h b j
  have hne : (e.offer b x p.1).target x ≠ e.imageSite b p j :=
    fun ha => ex (image_injective he h hx hj ha)
  change (e.offer b x p.1).value + ↑(flatLevel ((e.offer b x p.1).target x)
    (before (e.imageSite b p j) p).2) ≤ _
  rw [flat_before_eq h hne]
  exact e.other_le_comparison h b ex

end Experiment

end Response

end
end KPZ
