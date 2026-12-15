module

public import KPZ.Response.FromKernel

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Equilibrium

/-- The one-site part of (stationary-intrinsic-upper), at unit spatial radius. -/
def ProfileMoments (ρ : ProbabilityMeasure Profile) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ i : ℤ,
    (i.natAbs:ℝ) ≤ spatialWidth t → NormBound (ρ : Measure Profile) (pinned i) m (C * beta t)

variable {ρ : ProbabilityMeasure Profile} {V D : ℝ≥0}

theorem JointLimits.width_lower (h : JointLimits V D) (hV : 0 < V) (hD : 0 < D)
    (hg : BetaGrowth) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, beta n ^ 2 ≤ K * spatialWidth n := by
  have hd := NNReal.coe_pos.mpr hD
  have hv := NNReal.coe_pos.mpr hV
  refine ⟨2*V/D,by positivity,?_⟩
  have hu := div_pos hd hv
  filter_upwards [(h.width_ratio hV hg.tendsto).eventually (lt_mem_nhds (half_lt_self hu))]
    with n hn
  have ha := beta_pos n
  field_simp at hn ⊢
  linarith

theorem width_cut (hg : BetaGrowth) {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 1 ≤ x) :
    ∃ n : ℕ, N ≤ n ∧ x ≤ spatialWidth n ∧ spatialWidth n ≤ (N+2) * x := by
  classical
  have h : ∃ n : ℕ, N ≤ n ∧ x ≤ spatialWidth n :=
    ((eventually_ge_atTop N).and (((spatialWidth_tendsto hg).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop x)).exists
  let n := Nat.find h
  obtain ⟨hn,hx'⟩ := Nat.find_spec h
  refine ⟨n,hn,hx',?_⟩
  rcases eq_or_lt_of_le (show N ≤ n from hn) with he|he
  · rw [← he]
    apply (spatialWidth_le _).trans
    rw [NNReal.coe_natCast]
    exact (by linarith : (N:ℝ) ≤ N+2).trans (le_mul_of_one_le_right (by positivity) hx)
  have hn₁ : n-1 < n := by omega
  have hm : N ≤ n-1 := by omega
  have hm₁ : 0 < ((n-1:ℕ):ℝ≥0) := by exact_mod_cast (show 0 < n-1 by omega)
  have hm₂ : spatialWidth (n-1:ℕ) < x :=
    lt_of_not_ge fun hu => Nat.find_min h hn₁ ⟨hm,hu⟩
  have hh := (spatialWidth_ratio hm₁ (s := n) (by exact_mod_cast hn₁.le)).1
  have hn₀ : 0 < n := by omega
  rw [NNReal.coe_natCast,NNReal.coe_natCast,div_le_div_iff₀ (by positivity)
    (width_pos_nat hn₀)] at hh
  have hw := width_pos_nat hn₀
  have hl : (n:ℝ) ≤ 2*((n-1:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-1) by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N] :
    (2:ℝ) ≤ N+2) (by linarith : 0 ≤ x))
  have hu := NNReal.coe_pos.mpr hm₁
  rw [NNReal.coe_natCast] at hu
  apply le_of_mul_le_mul_left _ hu
  exact hh.trans ((mul_le_mul hm₂.le hl (by positivity) (by linarith)).trans_eq (by ring))

theorem ProfileMoments.diffusive_of_bound (h : ProfileMoments ρ) (hg : BetaGrowth)
    (hb : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, beta n ^ 2 ≤ K * spatialWidth n) :
    Diffusive (stationaryLaw ρ) := by
  intro m hm
  obtain ⟨K,hK,hk⟩ := hb
  obtain ⟨C,hC,hc⟩ := h m hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hk.and (tendsto_natCast_atTop_atTop.eventually hc)))
  refine ⟨C*√(K*(N+2)),by positivity,?_⟩
  intro i
  rcases eq_or_ne i 0 with hi|hi
  · subst i
    rw [show walk 0 = 0 from funext walk_zero]
    exact ⟨MemLp.zero,by rw [lpNorm_zero]; positivity⟩
  obtain ⟨n,hn,h₁,h₂⟩ := width_cut hg (hN N le_rfl).1 (x := i.natAbs)
    (by exact_mod_cast (show 1 ≤ i.natAbs by omega))
  obtain ⟨_,h₃,h₄⟩ := hN n hn
  have h₅ := h₄ i h₁
  have hh : NormBound (stationaryLaw ρ) (walk i) m (C*beta n) := by
    have hw : walk i ∘ realSlopes = pinned i := funext fun y => walk_realSlopes y i
    unfold stationaryLaw
    constructor
    · rw [memLp_map_measure_iff (measurable_walk i).aestronglyMeasurable
        measurable_realSlopes.aemeasurable,hw]
      exact h₅.finite
    · rw [← toReal_eLpNorm,eLpNorm_map_measure (measurable_walk i).aestronglyMeasurable
        measurable_realSlopes.aemeasurable,toReal_eLpNorm,hw]
      exact h₅.bound
  refine hh.mono ?_
  rw [mul_assoc,← sqrt_mul (by positivity),mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact le_sqrt_of_sq_le (h₃.trans (mul_le_mul_of_nonneg_left h₂ hK.le))

theorem ProfileMoments.diffusive (h : ProfileMoments ρ) (hj : JointLimits V D)
    (hV : 0 < V) (hD : 0 < D) (hg : BetaGrowth) : Diffusive (stationaryLaw ρ) := by
  exact h.diffusive_of_bound hg (hj.width_lower hV hD hg)

end Response

end
end KPZ
