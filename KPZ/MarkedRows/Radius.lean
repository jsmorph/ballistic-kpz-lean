module

public import KPZ.MarkedRows.Selected
public import KPZ.Range.Theorem

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Centered Real

variable {s : ℝ≥0} {ω : Slice} {x y : ℤ} {r C D p u : ℝ}

def rate (C D p u q : ℝ) := 1+C+(C+D)*q+(C^2+D^2)*u^p

def radius (C D p u q : ℝ) := max 1 (rate C D p u q)

theorem rate_control {q : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : 1 ≤ p) (hu : 1 ≤ u)
    (hq : 0 ≤ 1+q+C*u^p) (hr : 0 ≤ r) (hl : r ≤ D*(q+D*u)) :
    radius C D p u q = rate C D p u q ∧
    1+C*(1+q+C*u^p) ≤ radius C D p u q ∧ r ≤ radius C D p u q := by
  have hc := zero_le_one.trans hC
  have hd := zero_le_one.trans hD
  have hu' : u ≤ u^p := by simpa using rpow_le_rpow_of_exponent_le hu hp
  have h₁ : r ≤ D*(q+D*u^p) := hl.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu' hd)) hd)
  have h₂ := mul_nonneg hc hq
  have h₃ : rate C D p u q = 1+C*(1+q+C*u^p) + D*(q+D*u^p) := by unfold rate;ring
  rw [radius,max_eq_right (by linarith only [h₃,h₁,h₂,hr] : 1 ≤ rate C D p u q)]
  exact ⟨rfl,le_trans (le_add_of_nonneg_right (hr.trans h₁)) h₃.ge,
    h₁.trans ((le_add_of_nonneg_left (add_nonneg zero_le_one h₂)).trans h₃.ge)⟩

structure FitsLeg (s : ℝ≥0) (ω : Slice) (x y : ℤ) (r : ℝ) : Prop where
  jump : |(y:ℝ)-x| ≤ r * spatialWidth s
  reference : Centered.reference s (y-x) ≤ r * beta s
  leg : ∀ B : Box, (∀ z : ℤ, |(z:ℝ)-x| ≤ r * spatialWidth s → z ∈ B) →
    ∃ k, Leg (ω B) x y k ∧ Q0 s x y ω = speed*s-k

theorem fits_of_bounded (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : 1 ≤ p) (hu : 1 ≤ u)
    (hb : Range.Bounded s C p u ω) (hl : Lower s 1 D u ω)
    (hc : Consistent ω) (hd : ∀ z, FiniteDepth ω z)
    (hx : |(x:ℝ)| ≤ spatialWidth s) (hy : passageScore x y ω ≠ ⊥) :
    let q := Q0 s x y ω / beta s
    radius C D p u q = rate C D p u q ∧ FitsLeg s ω x y (radius C D p u q) := by
  let q := Q0 s x y ω / beta s
  obtain ⟨hq,hf⟩ := hb.safe hc hd x y hx hy
  have hr := (B_nonneg s (y-x)).trans (reference_lower _ _)
  have he : reference s (y-x)/beta s ≤ D*(q+D*u) := by
    rw [div_le_iff₀ (beta_pos s),mul_assoc,add_mul]
    unfold q
    rw [div_mul_cancel₀ _ (beta_pos s).ne']
    exact hl x y (by rwa [one_mul]) hy
  obtain ⟨e,h₁,h₂⟩ := rate_control hC hD hp hu hq (div_nonneg hr (beta_pos _).le) he
  have hs := (abs_nonneg _).trans hx
  have h (z : ℤ) (hz : |(z:ℝ)| ≤ C*(1+q+C*u^p)*spatialWidth s) :
      |(z:ℝ)-x| ≤ radius C D p u q*spatialWidth s := by
    apply (abs_sub _ _).trans
    linarith only [hz,hx,mul_le_mul_of_nonneg_right h₁ hs]
  refine ⟨e,⟨?_,(div_le_iff₀ (beta_pos _)).mp h₂,fun B hB => hf B fun z hz => hB z (h z hz)⟩⟩
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hy
  obtain ⟨A,w,hw,hw',he'⟩ := score_has_path hk.symm
  have hv := (hb x hx A w hw).2 w [] (List.append_nil _).symm
  rw [hw',he'] at hv
  apply h
  rwa [show q = (speed*s-k)/beta s by unfold q Q0;rw [score0_eq hk.symm]]


theorem FitsLeg.translate {a : ℤ}
    (h : FitsLeg s (relabel (Equiv.addRight a) ω) (x-a) (y-a) r) :
    FitsLeg s ω x y r := by
  refine ⟨?_,?_,fun B hB => ?_⟩
  · simpa only [Int.cast_sub,sub_sub_sub_cancel_right] using h.jump
  · simpa only [sub_sub_sub_cancel_right] using h.reference
  let e := Equiv.addRight a
  have he (z : ℤ) (hz : |(z:ℝ)-↑(x-a)| ≤ r*spatialWidth s) : z ∈ (boxes e).symm B := by
    have hm : z+a ∈ B := hB _ (by
      rw [Int.cast_add,add_sub_assoc,← neg_sub,← sub_eq_add_neg]
      rwa [Int.cast_sub] at hz)
    exact Finset.mem_map.mpr ⟨z+a,hm,by simp [e]⟩
  obtain ⟨k,hk,hq⟩ := h.leg _ he
  rw [Q0_shift,sub_add_cancel,sub_add_cancel] at hq
  refine ⟨k,?_,hq⟩
  have ht := hk.shift a
  rw [sub_add_cancel,sub_add_cancel] at ht
  unfold relabel at ht
  rw [show boxes (Equiv.addRight a) ((boxes e).symm B) = B from
    (boxes e).apply_symm_apply B,List.map_map] at ht
  simpa using ht

end
end KPZ.MarkedRows
