module

public import KPZ.Response.Gap

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

variable {e : Experiment κ} {j x y : ℤ} {p : Slices} {b : ℝ}

def continuation (p : Slices) (x : ℤ) := flatLevel x p.2

def imageSite (e : Experiment κ) (b : ℝ) (p : Slices) (j : ℤ) :=
  (e.offer b j p.1).target j

def advanceGap (e : Experiment κ) (b : ℝ) (p : Slices) (j : ℤ) :=
  e.G b (before (e.imageSite b p j) p)

def lossAt (e : Experiment κ) (b : ℝ) (p : Slices) (j y : ℤ) :=
  (e.offer b j p.1).discard (e.offer b y p.1) y (continuation p)

theorem image_strict (he : e.Separated) (h : Marked p)
    (hxy : x < y) (hy : (e.offer b y p.1).Active) :
    e.imageSite b p x < e.imageSite b p y :=
  target_strict he h.1.1 h.legal.left hxy hy

theorem image_injective (he : e.Separated) (h : Marked p)
    (hx : (e.offer b x p.1).Active) (hy : (e.offer b y p.1).Active)
    (heq : e.imageSite b p x = e.imageSite b p y) : x = y := by
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · exact ((image_strict he h hxy hy).ne heq).elim
  · exact hxy
  · exact ((image_strict he h hxy hx).ne heq.symm).elim

theorem offer_at (e : Experiment κ) (h : Marked p) (b : ℝ) (j : ℤ) :
    e.offer b j (after j p).1 = (e.offer b j p.1).boost := by
  unfold offer Offer.boost
  rw [e.A.arrive_at h,e.B.arrive_at h,add_right_comm (e.B.arrive j p.1)]

theorem offer_neighbor (e : Experiment κ) (h : Marked p) (b : ℝ) (hy : y = j-1 ∨ y = j+1) :
    e.offer b y (after j p).1 = (e.offer b j p.1).combine (e.offer b y p.1) := by
  unfold offer Offer.combine
  rw [e.A.arrive_neighbor h hy,e.B.arrive_neighbor h hy,max_add,max_comm,
    max_comm (e.B.arrive y p.1 + ↑b)]

theorem offer_away (e : Experiment κ) (h : Marked p) (b : ℝ) (hy : y < j-1 ∨ j+1 < y) :
    e.offer b y (after j p).1 = e.offer b y p.1 := by
  unfold offer
  rw [e.A.arrive_away h hy,e.B.arrive_away h hy]

theorem after_inactive (h : Marked p) (hj : ¬ (e.offer b j p.1).Active) :
    e.G b (after j p) = e.G b p := by
  refine congrArg (WithBot.unbotD 0) (iSup_congr fun y => ?_)
  unfold candidate
  by_cases h₁ : y = j
  · subst y
    rw [e.offer_at h,Offer.payoff_boost,Offer.inactive_payoff hj,
      show (e.offer b j p.1).value = ⊥ from not_ne_iff.mp hj,WithBot.bot_add]
  by_cases h₂ : y = j-1 ∨ y = j+1
  · rw [e.offer_neighbor h b h₂,Offer.combine_inactive hj]
    rfl
  · rw [e.offer_away h b (show y < j-1 ∨ j+1 < y by omega)]
    rfl

theorem before_inactive (h : Marked p)
    (hj : ∀ x, (e.offer b x p.1).Active → e.imageSite b p x ≠ j) :
    e.G b (before j p) = e.G b p := by
  refine congrArg (WithBot.unbotD 0) (iSup_congr fun x => ?_)
  change (e.offer b x p.1).payoff x (continuation (before j p)) =
    (e.offer b x p.1).payoff x (continuation p)
  by_cases hx : (e.offer b x p.1).Active
  · have hne := hj x hx
    unfold imageSite at hne
    simp only [Offer.payoff,continuation,flat_before_eq h hne]
  · rw [Offer.inactive_payoff hx,Offer.inactive_payoff hx]

theorem candidate_le_before (e : Experiment κ) (h : Marked p) (b : ℝ) (x j : ℤ) :
    e.candidate b x p ≤ ↑(e.G b (before j p)) := by
  apply le_trans _ (e.le_G b (h.before j).left x)
  unfold candidate Offer.payoff
  apply add_le_add_right
  apply WithBot.coe_le_coe.mpr
  let y := (e.offer b x p.1).target x
  change flatLevel y p.2 ≤ flatLevel y (before j p).2
  by_cases hy : y = j
  · rw [hy]
    have hh := (Link.stay j).continue_le h
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hh
  · exact (flat_before_eq h hy).ge

theorem after_source (e : Experiment κ) (h : Marked p) (b : ℝ) (j : ℤ) :
    e.candidate b j (after j p) ≤ ↑(e.advanceGap b p j) := by
  apply le_trans _ (e.le_G b (h.before (e.imageSite b p j)).left j)
  rw [candidate,e.offer_at h,Offer.payoff_boost,candidate,Offer.payoff]
  apply add_le_add_right
  apply WithBot.coe_le_coe.mpr
  simpa [imageSite,before,after] using (Link.stay (e.imageSite b p j)).continue_le h

theorem after_neighbor (e : Experiment κ) (h : Marked p) (b : ℝ) (hy : y = j-1 ∨ y = j+1) :
    max (e.candidate b y (after j p)) (e.lossAt b p j y) =
      max ((e.offer b j p.1).payoff y (continuation p)) (e.candidate b y p) := by
  rw [candidate,e.offer_neighbor h b hy]
  exact (Offer.combine_payoff _ _ _ _).symm

theorem move_neighbor (e : Experiment κ) (h : Marked p) (b : ℝ) (hy : y = j-1 ∨ y = j+1) :
    (e.offer b j p.1).payoff y (continuation p) ≤ ↑(e.advanceGap b p j) := by
  apply le_trans _ (e.le_G b (h.before (e.imageSite b p j)).left j)
  rw [Offer.payoff,candidate,Offer.payoff]
  apply add_le_add_right
  apply WithBot.coe_le_coe.mpr
  have h₀ : Link (e.imageSite b p j) (e.imageSite b p j) ((e.offer b j p.1).target y) 0 := by
    rcases hy with rfl|rfl
    · rw [Offer.target_sub]; exact Link.down _
    · rw [Offer.target_add]; exact Link.up _
  simpa [continuation,imageSite,before] using h₀.continue_le h

end Experiment

end Response

end
end KPZ
