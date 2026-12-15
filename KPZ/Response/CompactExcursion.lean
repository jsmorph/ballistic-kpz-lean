module

public import KPZ.Response.CompactCrossing
public import KPZ.Response.PathCosts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

namespace Force

open Fields

variable {t : ℝ≥0} {C D c u : ℝ} {x y : ℤ} {ω η : Slice} {J : Box} {R : ℕ}

theorem joined_visit {a w : List Move} (h : visits (endpoint x a) w y) :
    visits x (a++w) y := by
  obtain ⟨r,s,rfl,rfl⟩ := h
  exact ⟨a++r,s,(List.append_assoc _ _ _).symm,endpoint_append _ _ _⟩

theorem distance (ht : 0 < t) (hc : 0 < c) (hC : 0 < C) (hu : 1 ≤ u)
    (h : PathCosts (t+t) c u (join (ω,η))) (ha : ω ∈ reach 0 x (speed*t-C*beta t))
    {w : List Move} (hw : Segment η x w) (hs : speed*t-u*beta t ≤ score w)
    (hy : visits x w y) :
    |(y:ℝ)| ≤ (4*(C+2)/c)*u*spatialWidth t := by
  obtain ⟨a,ha,rfl,he⟩ := ha
  obtain ⟨B,h₁,h₂⟩ := (ha.and hw).exists
  have hh := h.2 B _ y (h₁.append h₂) (joined_visit hy)
  rw [score_append,Nat.cast_add,NNReal.coe_add] at hh
  have hb := beta_mono ht (le_add_of_nonneg_right ht.le)
  have hu' := (zero_lt_one.trans_le hu)
  have hT : 0 < t+t := by positivity
  have hd : costSlope (t+t) (c/2) * |(y:ℝ)| ≤ ((C+2)*u)*beta (t+t) := by
    have h₃ := mul_le_mul_of_nonneg_left hb hu'.le
    have h₄ := mul_le_mul_of_nonneg_left (hb.trans
      (le_mul_of_one_le_left (beta_pos _).le hu)) hC.le
    linarith only [h₃,h₄,hh,he,hs]
  have hw : spatialWidth (t+t) ≤ 2*spatialWidth t := by
    simpa [add_div] using width_div hT (by norm_num : (1:ℝ≥0) ≤ 2)
  have hw' := spatialWidth_pos hT
  have h₃ : |(y:ℝ)| ≤ (2*(C+2)/c)*u*spatialWidth (t+t) := by
    apply le_of_mul_le_mul_left _ (costSlope_pos hT (half_pos hc))
    apply hd.trans_eq
    unfold costSlope
    generalize hW : spatialWidth (t+t) = W
    rw [hW] at hw'
    field_simp
  exact h₃.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring))

def escaped (J : Box) (t : ℝ≥0) (u : ℝ) (R : ℕ) :=
  {η : Slice | ∃ x ∈ J, ∃ w : List Move, Segment η x w ∧ speed*t-u*beta t ≤ score w ∧
    ¬inside (window 0 R) x w}

theorem escape_bound (ht : 0 < t) (hc : 0 < c) (hC : 0 < C) (hu : 1 ≤ u)
    (h₀ : 0 ∈ J) (hR : (4*(C+2)/c)*u*spatialWidth t ≤ R)
    (h : 1/2 ≤ (clocks t).real (allPairs J J (speed*t-C*beta t))) :
    1/2 * (clocks t).real (escaped J t u R) ≤
      (clocks (t+t)).real {ω | ¬PathCosts (t+t) c u ω} := by
  apply product_bound (pathCosts_measurable _ _ _).compl (by norm_num) measureReal_nonneg h le_rfl
  rintro ω hω η ⟨x,hx,w,hw,hs,hn⟩ he
  apply hn
  apply inside.of_visits
  intro y hy
  rw [mem_window,sub_zero,← Nat.cast_le (α := ℝ),cast_abs_int]
  exact (distance ht hc hC hu he (hω _ h₀ _ hx) hw hs hy).trans hR

theorem compact_excursion (ha : AngularContraction) (hg : BetaGrowth) (hk : LocalKernel 0.99)
    (hD : 0 < D) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ J, Compact t D J → 0 ∈ J →
      ∀ u : ℝ, 1 ≤ u → ∀ R : ℕ, K*u*spatialWidth t ≤ R →
      (clocks t).real (escaped J t u R) ≤ K/u^m := by
  obtain ⟨C,hC,h⟩ := compact_crossing ha hk hD
  obtain ⟨c,hc,_,hs⟩ := path_cost_tails hk.estimates_of_fixed hg
  obtain ⟨A,hA,hp⟩ := hs m
  let K := 4*(C+2)/c + 2*A
  have ht : Tendsto (fun t : ℝ≥0 => t+t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right t.coe_nonneg) tendsto_id
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,ht.eventually hp] with t ht hs hp J hJ h₀ u hu R hR
  have hw := spatialWidth_pos ht
  have hu' := zero_lt_one.trans_le hu
  have hR' : 4*(C+2)/c*u*spatialWidth t ≤ R := by
    apply le_trans _ hR
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hu'.le) hw.le
  have hh := (escape_bound ht hc hC hu h₀ hR' (hs _ hJ)).trans (hp u hu)
  apply le_trans _ (div_le_div_of_nonneg_right (show 2*A ≤ K from
    le_add_of_nonneg_left (by positivity)) (by positivity))
  rw [mul_div_assoc]
  linarith only [hh]

end Force

end Response

end
end KPZ
