module

public import KPZ.Response.Shells

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

/-- A bound on the score in terms of every site visited, including incursions
outside the interval between the endpoints. -/
def PathCosts (t : ℝ≥0) (c u : ℝ) (ω : Slice) : Prop :=
  GoodSite t c u 0 ω ∧
  ∀ B w y, Path (ω B) 0 w → visits 0 w y →
    score w + costSlope t (c/2) * |(y:ℝ)| ≤ speed*t + u*beta t

theorem pathCosts_measurable (t : ℝ≥0) (c u : ℝ) :
    MeasurableSet {ω | PathCosts t c u ω} := by
  unfold PathCosts
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine (goodSite_measurable _ _ _ _).inter (MeasurableSet.iInter fun B => ?_)
  let E := {r : History | ∀ w y, Path r 0 w → visits 0 w y →
    score w + costSlope t (c/2) * |(y:ℝ)| ≤ speed*t + u*beta t}
  exact (show MeasurableSet E from MeasurableSet.of_discrete).preimage (measurable_pi_apply B)

variable {t : ℝ≥0} {c u : ℝ}

theorem slope_shell {x : ℤ} {j : ℕ} (ht : 0 < t) (hc : 0 ≤ c)
    (hx : j * spatialWidth t ≤ |(x:ℝ)|) :
    c*j*beta t ≤ costSlope t c * |(x:ℝ)| := by
  have hw := spatialWidth_pos ht
  have hs : 0 ≤ costSlope t c := mul_nonneg hc (div_nonneg (beta_pos _).le hw.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hx hs)
  unfold costSlope
  exact le_of_eq (by field_simp)

theorem PathCosts.of_shells {ω : Slice} (ht : 0 < t) (hc : 0 < c) (h : GoodCell t c u 0 ω)
    (hs : ∀ j : ℕ, ExcursionBound t c (u + c/2*j) (shell t j) ω) :
    PathCosts t c u ω := by
  refine ⟨h 0 (zero_mem_cell (cellSize_pos ht)),?_⟩
  intro B w y hp hy
  obtain ⟨x,hx,hm⟩ := visits.farthest 0 w
  obtain ⟨j,hj,hr⟩ := exists_shell ht x
  have hi : inside (window 0 (shell t j)) 0 w := by
    apply inside.of_visits
    intro z hz
    rw [mem_window,sub_zero]
    exact (hm _ hz).trans hr
  have h₁ := hs j B 0 w x hp hi hx
  rw [Int.cast_zero,sub_zero] at h₁
  have h₂ := slope_shell ht (half_pos hc).le hj
  have he : |(y:ℝ)| ≤ |(x:ℝ)| := by rw [← cast_abs_int,← cast_abs_int]; exact_mod_cast hm _ hy
  have h₃ := mul_le_mul_of_nonneg_left he (costSlope_pos ht (half_pos hc)).le
  have h₄ : costSlope t c = 2 * costSlope t (c/2) := by unfold costSlope; ring
  rw [h₄] at h₁
  linarith

private theorem path_cost_shell_bound {m : ℕ} {C : ℝ}
    (ht : 1 ≤ t) (hu : 1 ≤ u) (hc : 0 < c) (hc' : c/2 ≤ 1) (hC : 0 < C)
    (h : ∀ R : ℕ, ∀ u : ℝ, 0 < u → (clocks t).real {ω | ¬ExcursionBound t c u R ω} ≤
      C * (1+R/spatialWidth t) / u^(m+1+2)) :
    (clocks t).real (⋃ j : ℕ, {ω | ¬ExcursionBound t c (u + c/2*j) (shell t j) ω}) ≤
      (11*C / (c/2)^(1+2) * shellSum) / u^m := by
  have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
  have hu' := zero_lt_one.trans_le hu
  apply shell_bound (r := 1) hu (half_pos hc) hc' (by positivity : 0 ≤ 11*C)
  intro j
  apply (h (shell t j) _ (by positivity)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs := (div_le_iff₀ hw).mpr (shell_size ht j)
  rw [pow_one]
  linarith [mul_le_mul_of_nonneg_left hs hC.le, mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) j)]

def PathCostTails (c : ℝ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u →
    (clocks t).real {ω | ¬PathCosts t c u ω} ≤ C / u^m

theorem path_cost_tails (hk : KernelEstimates) (hg : BetaGrowth) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ PathCostTails c := by
  obtain ⟨c,hc,hc',hs⟩ := site_cost_tails hk
  refine ⟨c,hc,by linarith,?_⟩
  obtain ⟨f,a,δ,ha,hδ,hf⟩ := excursion_scale hg
  have hδ' := lt_add_of_pos_right (1:ℝ) hδ
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt 8 hδ'
  intro m
  obtain ⟨A,hA,h₁⟩ := hs m
  obtain ⟨B,hB,h₂⟩ := hs (m+M+1+2)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and h₂)
  obtain ⟨C,hC,he⟩ := excursion_tail (m := m+M+1+2)
    (hM.le.trans (pow_le_pow_right₀ hδ'.le (by omega)))
    (hT T le_rfl).1 ha hδ hc hc' hB hf (fun t ht => (hT t ht).2)
  let L := 11*C / (c/2)^(1+2) * shellSum
  have hL : 0 < L := mul_pos (by positivity) shellSum_pos
  refine ⟨A+L,by positivity,?_⟩
  filter_upwards [h₁,eventually_ge_atTop T] with t ht ht'
  intro u hu
  have ht₁ := (hT t ht').1
  have hu' := zero_lt_one.trans_le hu
  have hl := path_cost_shell_bound ht₁ hu hc (by linarith) hC (he t ht')
  have hsub : {ω | ¬PathCosts t c u ω} ⊆ {ω | ¬GoodCell t c u 0 ω} ∪
      ⋃ j : ℕ, {ω | ¬ExcursionBound t c (u + c/2*j) (shell t j) ω} := by
    intro ω hω
    by_contra hn
    apply hω
    simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_iUnion,not_or,not_not,
      not_exists] at hn
    exact PathCosts.of_shells (zero_lt_one.trans_le ht₁) hc hn.1 hn.2
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  rw [add_div]
  exact add_le_add (ht u hu' 0) (hl.trans (div_le_div_of_nonneg_left hL.le (by positivity)
    (pow_le_pow_right₀ hu (by omega))))

end Response

end
end KPZ
