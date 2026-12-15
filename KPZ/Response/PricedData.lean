module

public import KPZ.Response.OfferMatch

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

/-- Translation of the integration variable preserves the price relative
to the free gap, so both priced classes have the same offset d. -/
structure PricedData (e f : Experiment κ) (p q : Slices) (z t : ℤ)
    (L b b' θ d : ℝ) : Prop where
  data : e.OptionData f p q z t L
  source : Marked p
  target : Marked q
  nonneg : 0 ≤ L
  floor : e.benchmark b p - L = θ
  left : f.A.free (join q) = e.A.free (join p) + d
  right : f.B.free (join q) + b' = e.B.free (join p) + b + d

variable {e f : Experiment κ} {p q : Slices} {z t j x w : ℤ} {L b b' θ d : ℝ}

theorem OptionData.priced (h : e.OptionData f p q z t L) (hp : Marked p) (hq : Marked q)
    (hL : 0 ≤ L) (b : ℝ) :
    e.PricedData f p q z t L b (b + (f.freeGap q - e.freeGap p))
      (e.benchmark b p - L) (f.A.free (join q) - e.A.free (join p)) := by
  exact ⟨h,hp,hq,hL,rfl,by ring,by unfold freeGap; ring⟩

namespace PricedData

theorem floor_eq (h : e.PricedData f p q z t L b b' θ d) :
    f.benchmark b' q - L = θ+d := by
  rw [← h.floor,benchmark,benchmark,h.left,h.right,max_add_add_right]
  ring

theorem symm (h : e.PricedData f p q z t L b b' θ d) :
    f.PricedData e q p (z+t) (-t) L b' b (θ+d) (-d) :=
  ⟨h.data.symm,h.target,h.source,h.nonneg,h.floor_eq,
    by linarith only [h.left],by linarith only [h.right]⟩

theorem price_eq (h : e.PricedData f p q z t L b b' θ d) :
    b' - f.freeGap q = b - e.freeGap p := by
  unfold freeGap
  linarith only [h.left,h.right]

private theorem labels (h : e.PricedData f p q z t L b b' θ d) {u v : Slice} {a a' : ℝ}
    (ha : Aligned (e.A.free (join p) - 5*L) (f.A.free (join q) - e.A.free (join p))
      (e.A.arrive x u + ↑a) (f.A.arrive (x+t) v + ↑a'))
    (hb : Aligned (e.B.free (join p) - 5*L) (f.B.free (join q) - e.B.free (join p))
      (e.B.arrive x u + ↑a) (f.B.arrive (x+t) v + ↑a')) :
    OfferMatch θ d (e.offer b x u) (f.offer b' (x+t) v) a a' := by
  constructor
  · rw [h.left,add_sub_cancel_left] at ha
    exact ha.raise (by linarith only [h.floor,h.nonneg,e.benchmark_left p b])
  · simp only [offer]
    rw [add_right_comm _ (↑b : WithBot ℝ),add_right_comm _ (↑b' : WithBot ℝ)]
    exact hb.shift (by linarith only [h.floor,h.nonneg,e.benchmark_right p b])
      (by linarith only [h.right])

theorem vacancy (h : e.PricedData f p q z t L b b' θ d)
    (hx : x = z ∨ x = z+1) (hw : z-1 ≤ w ∧ w ≤ z+1) :
    OfferMatch θ d (e.offer b x p.1) (f.offer b' (x+t) q.1)
      (flatLevel w p.2) (flatLevel (w+t) q.2) :=
  h.labels (h.data.left.vacancy hx hw) (h.data.right.vacancy hx hw)

theorem candidate (h : e.PricedData f p q z t L b b' θ d)
    (hj : j = z ∨ j = z+1) (hx : ↑θ ≤ e.candidate b x (after j p)) :
    f.candidate b' (x+t) (after (j+t) q) = e.candidate b x (after j p) + ↑d :=
  OfferMatch.payoff (fun w hw => h.labels
    (h.data.left.after_shift h.source h.target hj (y := x) (w := w) hw)
    (h.data.right.after_shift h.source h.target hj hw)) hx

private theorem floor_le (h : e.PricedData f p q z t L b b' θ d) (hj : j = z ∨ j = z+1) :
    max (e.G b (after j p)) θ + d ≤ max (f.G b' (after (j+t) q)) (θ+d) := by
  rcases le_total (e.G b (after j p)) θ with hl|hl
  · rw [max_eq_right hl]
    exact le_max_right _ _
  rw [max_eq_left hl]
  obtain ⟨x,_,hx⟩ := e.G_attained b (h.source.after j).left
  have hh := f.le_G b' (h.target.after (j+t)).left (x+t)
  rw [h.candidate hj ((WithBot.coe_le_coe.mpr hl).trans_eq hx.symm),hx,
    ← WithBot.coe_add,WithBot.coe_le_coe] at hh
  exact hh.trans (le_max_left _ _)

theorem G_eq (h : e.PricedData f p q z t L b b' θ d) (hj : j = z ∨ j = z+1) :
    max (f.G b' (after (j+t) q)) (θ+d) = max (e.G b (after j p)) θ + d := by
  refine le_antisymm ?_ (h.floor_le hj)
  have hh := h.symm.floor_le (j := j+t) (by omega)
  simp only [add_neg_cancel_right] at hh
  linarith

end PricedData

end Experiment

end Response

end
end KPZ
