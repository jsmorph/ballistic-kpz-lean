module

public import KPZ.RoadLower.Minimum

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Separation
open scoped Witness Classical

variable {a : PriceScales} {Λ n i j k m t J : ℕ} {w X : ℕ → ℝ} {N : ℕ → ℕ}
  {α u D c K δ b q A H S P : ℝ}

theorem GroupBound.lower (H : GroupBound α D c i t) (hD : 1 ≤ D) (hc : 0 < c)
    (hs : (2:ℝ) ≤ 2^i) (ht : D*2^t ≤ 2^i) (hA : Contact.price α i ≤ 1)
    (hw : Widths (penalty i) a.f w) (h : Eligible a (penalty i) w k n u)
    (hu : u ≤ angle α (i+t)) (hq : a.rate k ≤ Contact.price α (i+t))
    (h₁ : 1 ≤ ((2:ℝ)^i)^3*a.rate k) (h₂ : 1 ≤ ((2:ℝ)^i)^4*u)
    (hl : discount a/2*angle α i*a.rate k ≤ Contact.price α i*u)
    (h₃ : a.rate k ≤ discount a/2*(c/(2*(D*2^t)))^2*Contact.price α i) :
    min 1 (c/2)*amplitude α i*√(angle α i/w (k+1)) ≤ a.rate k*n := by
  have hd := zero_lt_one.trans_le hD
  have hp := h.admissible.positive
  have hv := angle_pos α i
  have ha := amplitude_pos α i
  have hq' := a.rate_pos k
  have hn := h.admissible.length
  have hx := (h.band.fits hw a.spacing).2
  have hc' : 0 < min 1 (c/2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (div_le_div_of_nonneg_left hv.le hp hx)) (mul_nonneg hc'.le ha.le)) ?_
  rcases le_total (amplitude α i*√(angle α i/u)) (a.rate k*n) with hcost|hcost
  · rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans hcost
  obtain ⟨l,hl₀,hg,hg'⟩ := group_minimum (by positivity : 0 < D*2^t)
    (by positivity : (0:ℝ)<2^i) hv hn hp
  have hn' := group_size hs ht (by positivity) ((div_le_one (by positivity : (0:ℝ)<2^i)).mp hA)
    hp (angle_one _ _) h₁ h₂ (Nat.cast_nonneg _) hcost hg'
  have hf := a.group.trans (h.size hw)
  have hbig : 1000/a.s ≤ ↑(l*n:ℕ)*u :=
    hf.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n hl₀)) hp.le)
  have hprice : Road.price (penalty i) a.s (l*n) u ≤ a.rate k * ↑(l*n:ℕ) := by
    refine (price_group hw.penalty a.params h.admissible hf hl₀).trans ?_
    rw [Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.bound (Nat.cast_nonneg _)
  have hg₀ := H a.s a.M a.params _ u _ (h.admissible.mul hl₀) hbig hn'
    (by rw [pow_add,mul_comm (2^i),← mul_assoc]; exact hg) hu hq' hq hprice
  have hr := group_rate (half_pos (discount_pos a)) hc (by positivity)
    (price_pos α i) hq' hv hp hl h₃
  have he := group_shortfall (by positivity : 0 < D*2^t) (by positivity : (0:ℝ) < 2^i)
    hq' hv hp hr hg' hg₀
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (by positivity : 0 ≤ amplitude α i*√(angle α i/u))).trans (by rwa [← mul_assoc])

theorem lower (A : Setup α) (a : PriceScales) : Contact.RoadLower a α := by
  obtain ⟨γ,hγ,hγ',h⟩ := group_bound A
  refine ⟨γ,hγ,hγ',?_⟩
  intro m _
  obtain ⟨t,D,c,hD,hc,h⟩ := h m
  have hd := zero_lt_one.trans_le hD
  have hf := discount_pos a
  obtain ⟨J,hJ⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one a.factor.le a.small).eventually_le_const
    (by positivity : 0 < min (1/(2:ℝ)^t) (discount a/2*(c/(2*(D*2^t)))^2)) |>.exists
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  refine ⟨min 1 (c/2),J,by positivity,?_⟩
  filter_upwards [h,coarse_floor a A.half,price_mesh a A.half,ht.eventually_ge_atTop 2,
    ht.eventually_ge_atTop (D*2^t),eventually_ge_atTop t,
    (price_limit A.half).eventually_le_const zero_lt_one] with
    i h h₀ hm hs ht hi hA htouch hdrop w N X hw k hk hk'
  have he := hw.valid k
  obtain ⟨h₁,h₂⟩ := h₀ _ _ _ hw k hk'
  have hb := hm w hw.toWidths i le_rfl (by omega)
  have hu := hm w hw.toWidths (i+t) (by omega) (by omega)
  obtain ⟨h₃,hq,h₄⟩ := late_index A.alpha.le hw.toWidths hk (le_min_iff.mp hJ).1 hu.2.2.2.2
  exact (h htouch hdrop).lower hD hc hs ht hA hw.toWidths he
    ((he.band.fits hw.toWidths a.spacing).2.trans h₄) hq h₁ h₂
    (later_scale hw.toWidths he (by omega) hb.2.2.2.1)
    (h₃.trans (mul_le_mul_of_nonneg_right (le_min_iff.mp hJ).2 (price_pos _ _).le))

theorem road_lower (hl : 0 < loss (1/4)) (a : PriceScales)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/2) : Contact.RoadLower a α := by
  obtain ⟨A⟩ := Dyad.setup hl hα hα'.le
  exact lower A a

end
end KPZ.RoadLower
