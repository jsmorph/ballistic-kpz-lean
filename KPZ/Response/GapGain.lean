module

public import KPZ.Response.Seam

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

variable {e : Experiment κ} {z j y : ℤ} {b : ℝ} {p : Slices}

theorem max_discard (he : e.Separated) (h : Marked p) (ho : e.Ordinary b)
    (z j y : ℤ) :
    max (↑(e.G b (after j p)))
        ((e.offer b z p.1).discard (e.offer b (z+1) p.1) y (continuation p)) =
      ↑(e.G b (after j p) + e.xTerm z j y b p) := by
  by_cases hs : e.Seam z b p.1
  · rw [hs.discard, ← WithBot.coe_max,xTerm,ite_eq_left hs,add_max,
      add_sub_cancel,add_zero,max_comm]
  · rw [no_discard he h ho hs,xTerm,ite_eq_right hs,add_zero,max_eq_left bot_le]

theorem xTerm_zero (h : ¬e.Seam z b p.1) (j y : ℤ) : e.xTerm z j y b p = 0 := by
  simp [xTerm,h]

theorem at_most_one (e : Experiment κ) (j : ℤ) (b : ℝ) (p : Slices) :
    e.xTerm j j (j+1) b p = 0 ∨ e.xTerm (j-1) j (j-1) b p = 0 := by
  by_cases hs : e.Seam j b p.1
  · apply Or.inr
    apply xTerm_zero
    intro hn
    have hl := hn.upper
    rw [sub_add_cancel] at hl
    exact hl hs.lower
  · exact Or.inl (xTerm_zero hs _ _)

theorem inactive_terms (hj : ¬ (e.offer b j p.1).Active) :
    e.xTerm j j (j+1) b p = 0 ∧ e.xTerm (j-1) j (j-1) b p = 0 := by
  constructor
  · exact xTerm_zero (fun hs => hj (active_iff.mpr (.inl hs.left))) _ _
  · apply xTerm_zero
    intro hs
    have hh := hs.right
    rw [sub_add_cancel] at hh
    exact hj (active_iff.mpr (.inr hh))

theorem gain_comparison (he : e.Separated) (h : Marked p) (ho : e.Ordinary b)
    (j : ℤ) :
    e.comparison b p j = ↑(e.G b (after j p) +
      (e.xTerm j j (j+1) b p + e.xTerm (j-1) j (j-1) b p)) := by
  have hl := max_discard he h ho (j-1) j (j-1)
  rw [sub_add_cancel,Offer.discard_comm] at hl
  have hr := max_discard he h ho j j (j+1)
  have hm (a u v : WithBot ℝ) : max a (max u v) = max (max a v) (max a u) := by
    rw [max_max_max_comm,max_self,max_comm v u]
  rw [comparison,hm,lossAt,lossAt,hr,hl,← WithBot.coe_max, max_add_add_left]
  rcases e.at_most_one j b p with he|he
  · rw [he,zero_add,max_eq_right (e.xTerm_nonneg _ _ _ _ _)]
  · rw [he,add_zero,max_eq_left (e.xTerm_nonneg _ _ _ _ _)]

theorem gain_eq (he : e.Separated) (h : Marked p) (ho : e.Ordinary b)
    (hj : (e.offer b j p.1).Active) :
    e.advanceGap b p j - e.G b (after j p) =
      e.xTerm j j (j+1) b p + e.xTerm (j-1) j (j-1) b p := by
  have hh := WithBot.coe_eq_coe.mp
    ((gap_comparison he h hj).trans (gain_comparison he h ho j))
  rw [hh,add_sub_cancel_left]

theorem xTerm_summable (e : Experiment κ) (h : Marked p) (b : ℝ) (f g : ℤ → ℤ) :
    Summable fun z => e.xTerm z (f z) (g z) b p := by
  apply summable_of_hasFiniteSupport
  apply (e.A.arrive_finite h.legal.left).subset
  intro z hz hn
  exact hz (xTerm_zero (fun hs => hs.left hn) _ _)

theorem density_summable (e : Experiment κ) (h : Marked p) (b : ℝ) :
    Summable fun z => e.density z b p :=
  (e.xTerm_summable h b id (·+1)).add (e.xTerm_summable h b (·+1) id)

theorem sum_terms (e : Experiment κ) (h : Marked p) (b : ℝ) :
    (∑' j, (e.xTerm j j (j+1) b p + e.xTerm (j-1) j (j-1) b p)) =
      ∑' z, e.density z b p := by
  have hl : Summable (fun z => e.xTerm z z (z+1) b p) := e.xTerm_summable h b id _
  have hr : Summable (fun z => e.xTerm z (z+1) z b p) := e.xTerm_summable h b _ id
  have hr' : Summable (fun j => e.xTerm (j-1) j (j-1) b p) := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      hr.comp_injective (Equiv.addRight (-1:ℤ)).injective
  simp only [density]
  rw [hl.tsum_add hr',hl.tsum_add hr]
  congr 1
  simpa [sub_eq_add_neg] using (Equiv.addRight (-1:ℤ)).tsum_eq
    (fun z => e.xTerm z (z+1) z b p)

theorem density_sum (he : e.Separated) (h : Marked p) (ho : e.Ordinary b) :
    -totalJump (e.G b) p = ∑' z, e.density z b p := by
  let S := (e.active_finite b h.legal.left).toFinset
  let r := e.imageSite b p
  let A := fun j => e.G b (after j p) - e.G b p
  let B := fun j => e.G b (before j p) - e.G b p
  have hs (j : ℤ) : j ∈ S ↔ (e.offer b j p.1).Active := Set.Finite.mem_toFinset _
  have ha (j : ℤ) (hj : j ∉ S) : A j = 0 := by
    exact sub_eq_zero.mpr (after_inactive h (mt (hs j).mpr hj))
  have hb (j : ℤ) (hj : j ∉ S.image r) : B j = 0 := by
    apply sub_eq_zero.mpr
    apply before_inactive h
    exact fun x hx heq => hj (Finset.mem_image.mpr ⟨x,(hs x).mpr hx,heq⟩)
  have hi : Set.InjOn r S := by
    intro x hx y hy ex
    exact image_injective he h ((hs x).mp hx) ((hs y).mp hy) ex
  have hsum : -totalJump (e.G b) p = ∑ j ∈ S, (B (r j) - A j) := by
    have hA : Summable A := summable_of_ne_finset_zero ha
    have hB : Summable B := summable_of_ne_finset_zero hb
    have hj (j : ℤ) : jump (e.G b) j p = A j - B j := by unfold jump A B; ring
    simp_rw [totalJump,hj]
    rw [hA.tsum_sub hB,tsum_eq_sum ha,tsum_eq_sum hb,Finset.sum_image hi,neg_sub,
      ← Finset.sum_sub_distrib]
  rw [hsum, ← e.sum_terms h b,tsum_eq_sum (s := S)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [← gain_eq he h ho ((hs j).mp hj)]
    unfold B A r advanceGap
    ring
  · intro j hj
    obtain ⟨hl,hr⟩ := inactive_terms (mt (hs j).mpr hj)
    rw [hl,hr,add_zero]

end Experiment

end Response

end
end KPZ
