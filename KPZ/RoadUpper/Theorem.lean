module

public import KPZ.RoadUpper.Period

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

open Separation hiding duration

variable {σ v δ C : ℝ} {a : PriceScales} {w : ℕ → ℝ} {J k Λ : ℕ}

theorem least_budget {N : ℕ → ℕ} {X : ℕ → ℝ} {T u : ℝ} (h : LeastPrices a Λ w N X) (k : ℕ)
    (hr : a.rate k ≤ price α j)
    (hN : (n:ℝ) ≤ 2*(T*2^j)) (he : Eligible a Λ w k n u) :
    budget a N k ≤ 2*T*amplitude α j := by
  have hn := (Nat.cast_le (α := ℝ) |>.mpr (h.least k n u he)).trans hN
  apply (mul_le_mul hr hn (Nat.cast_nonneg _) (price_pos _ _).le).trans
  rw [price]
  exact le_of_eq (by field_simp)

theorem of_model (A : Setup α) (h : ModelBound α (a.s/2) C (discount a))
    (hC : (C+2)*(1+a.s) ≤ a.ratio) : Fields.Contact.RoadUpper a α := by
  have hs := a.params.positive
  have hd := discount_pos a
  obtain ⟨J,B,hJ,_,hm⟩ := mesh_bound A (half_pos hs) h
  let T := max (2^J:ℝ) (2000*(B+2+2^J)/(discount a*a.s))
  have hT : (2:ℝ)^J ≤ T := le_max_left _ _
  have hT' : 2000*(B+2+2^J) ≤ T*discount a*a.s := by
    rw [mul_assoc T,← div_le_iff₀ (by positivity)]
    exact le_max_right _ _
  have hT₀ : 0 < T := lt_of_lt_of_le (by positivity) hT
  refine ⟨2*T,by positivity,?_⟩
  have hv := radius_large A.alpha A.half
  have hu := hv.const_mul_atTop hd
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hv.eventually_ge_atTop 1).and
    ((hu.eventually_ge_atTop a.H).and (((hu.const_mul_atTop hs).eventually_ge_atTop 2).and
      ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually_ge_atTop
        (a.M:ℝ)))))
  filter_upwards [hm,price_mesh a A.half,eventually_ge_atTop M,
    penalty_limit.eventually (eventually_gt_atTop 0)] with i hm hi hi' hΛ w N X h j hj hj'
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hM j (hi'.trans hj)
  obtain ⟨_,_,hr,hl,hu⟩ := hi w h.toWidths j hj hj'
  obtain ⟨n,u,hn,he⟩ := eligible hΛ h.toWidths hJ hC hT hT' hl hu h₀ h₁ h₂ h₃
    (hm w h.toWidths j hj hj')
  exact least_budget h _ hr hn he

theorem road_upper {M : ℕ} (hs : Road.Parameters s M) (hl : 0 < loss (1/4)) :
    ∃ R : ℝ, ∀ a : PriceScales, a.s = s → a.M = M → R ≤ a.ratio →
      ∀ α : ℝ, 0 < α → α < 1/2 → Fields.Contact.RoadUpper a α := by
  obtain ⟨C,_,h⟩ := model_bound hl (half_pos hs.positive) (by linarith [hs.small])
  refine ⟨(C+2)*(1+s),?_⟩
  intro a he _ hr α hα hα'
  obtain ⟨A⟩ := Dyad.setup hl hα hα'.le
  subst s
  exact of_model A (h α A _ (discount_pos a)) hr

end
end KPZ.RoadUpper
