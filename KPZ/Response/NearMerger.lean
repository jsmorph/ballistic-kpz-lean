module

public import KPZ.Response.NearGain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

open Intervals

variable {e : Experiment κ} {j x z : ℤ} {R : ℝ} {p : Slices}

/-- At an adjacent pair of optimizers the left optimizer's rightmost
selection supplies the strict inequality needed for an open price interval. -/
theorem seam_of_ascent (h : Legal p) (ha : e.A.Last z p) (hb : e.B.Wins (z+1) p) :
    ∃ b, e.Seam z b p.1 := by
  have hs := ha.strict h (y := z+1) (by omega)
  have hr := e.B.through_le_free h z
  rw [Prizes.through] at hs hr
  obtain ⟨b,hb₁,hb₂⟩ : ∃ b, b < e.freeGap p ∧
      e.A.arrive (z+1) p.1 < e.B.arrive (z+1) p.1 + ↑b := by
    rw [Prizes.arrive_coe hb.reached]
    cases hx : e.A.arrive (z+1) p.1 using WithBot.recBotCoe with
    | bot =>
      refine ⟨e.freeGap p - 1,by linarith,?_⟩
      rw [← WithBot.coe_add]
      exact WithBot.bot_lt_coe _
    | coe a =>
      rw [hx,← WithBot.coe_add,WithBot.coe_lt_coe] at hs
      obtain ⟨b,hl,hu⟩ := exists_between (by
        unfold freeGap
        linarith only [hs,hb.eq] : a - e.B.prefixScore (z+1) p < e.freeGap p)
      exact ⟨b,hu,by rw [← WithBot.coe_add,WithBot.coe_lt_coe]; linarith⟩
  refine ⟨b,?_,hb₂⟩
  change e.B.arrive z p.1 + ↑b < e.A.arrive z p.1
  rw [Prizes.arrive_coe ha.1.reached]
  cases hy : e.B.arrive z p.1 using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    rw [hy,← WithBot.coe_add,WithBot.coe_le_coe] at hr
    rw [← WithBot.coe_add,WithBot.coe_lt_coe]
    unfold freeGap at hb₁
    linarith only [hr,ha.1.eq,hb₁]

theorem MergeAt.seam (hm : e.MergeAt j z p) (h : Marked p) :
    ∃ b, e.Seam z b p.1 :=
  seam_of_ascent (p := before j p) (h.before j) hm.1 hm.2.1.1

private theorem deficit {J : Prizes} (h : Marked p) (hw : J.Wins x (before j p))
    (hx : x = z ∨ x = z+1) :
    J.free (join p) - J.prefixScore x p - flatLevel x p.2 ≤ 2*P z p := by
  obtain ⟨y,⟨k,hk,he⟩,_⟩ := lastLink_exists h j x
  unfold Link at hk
  have hc : flatLevel x (before j p).2 = k + flatLevel y p.2 := by
    unfold flatLevel
    exact_mod_cast he
  have hh : J.prefixScore x p + flatLevel x (before j p).2 = J.free (join (before j p)) :=
    hw.eq
  have hp := P_pair p z (x := y) (y := x) (by omega) (by omega)
  have hk₁ : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
  linarith only [hc,hh,hp,hk₁,J.free_mono_ring h j]

theorem MergeAt.near (hm : e.MergeAt j z p) (h : Marked p) : e.Near z p (2*P z p) :=
  ⟨hm.seam h,deficit h hm.1.1 (Or.inl rfl),deficit h hm.2.1.1 (Or.inr rfl)⟩

theorem mergerTerm_pos (hm : 0 < e.mergerTerm j z p) : e.MergeAt j z p := by
  by_contra hn
  simp [mergerTerm,hn] at hm

theorem Y_pos (h : Marked p) (hy : 0 < e.Y z p) : e.Near z p (2*P z p) := by
  rcases lt_or_ge 0 (e.mergerTerm z z p) with hm|hm
  · exact (mergerTerm_pos hm).near h
  · unfold Y at hy
    exact (mergerTerm_pos (by linarith : 0 < e.mergerTerm (z+1) z p)).near h

theorem Y_bound (e : Experiment κ) (z : ℤ) (p : Slices) : e.Y z p ≤ 2 := by
  have h (j : ℤ) : e.mergerTerm j z p ≤ 1 := by simp [mergerTerm,Set.indicator]; split <;> norm_num
  unfold Y
  linarith [h z,h (z+1)]

/-- Both inequalities in (plc-near), including strict seam feasibility. -/
theorem near (hg : e.Gradient p R) (h : Marked p) (hpos : 0 < e.X z p + e.Y z p) :
    e.Near z p (R+2*P z p) := by
  by_cases hx : 0 < e.X z p
  · exact X_pos hg h hx
  obtain ⟨hs,ha,hb⟩ := Y_pos h (by linarith : 0 < e.Y z p)
  exact ⟨hs,ha.trans (le_add_of_nonneg_left hg.1),hb.trans (le_add_of_nonneg_left hg.1)⟩

end Experiment

end Response

end
end KPZ
