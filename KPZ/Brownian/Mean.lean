module

public import KPZ.Brownian.Normalize

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability Equilibrium
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw}
    {ν : FieldLaw} {ι : Type} [Fintype ι] [Nonempty ι] {a b : ℝ}

open Calibration

def SmallMixed (ρ : ProbabilityMeasure Profile) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    Response.MixedAt (Response.stationaryLaw ρ) ⌊L * spatialWidth n⌋₊ (ε * beta n^2)

private theorem inside (hl : Converges ρ κ A W σ ν) {x L : ℝ} (hx : |x| < L) :
    ∀ᶠ j in atTop, position (κ j) x ∈ window 0 ⌊L * spatialWidth (κ j)⌋₊ := by
  filter_upwards [hl.positive, (hl.point x).abs.eventually (gt_mem_nhds hx)] with j hn hy
  have hw := spatialWidth_pos (Nat.cast_pos.mpr hn)
  rw [Profiles.window_iff (mul_nonneg ((abs_nonneg x).trans hx.le) hw.le)]
  unfold Profiles.point at hy
  rw [abs_div, abs_of_pos hw] at hy
  exact (div_le_iff₀ hw).mp hy.le

theorem SmallMixed.max_test (h : SmallMixed ρ) (hρ : StationarySlopes ρ)
    (hl : Converges ρ κ A W σ ν) : MaxTest σ := by
  intro a b hab ι _ _ x v hx s
  obtain ⟨hi,ht⟩ := product_limit hρ hl s v x a b
  refine ⟨hi,?_⟩
  obtain ⟨D,hD⟩ := Finite.bddAbove_range (fun i => |x i|)
  let L := max D (max |a| |b|) + 1
  have hL : 0 < L := by unfold L; positivity
  have hp : max |a| |b| < L := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hz : ∀ᶠ j in atTop, ∀ i,
      position (κ j) (x i) ∈ window 0 ⌊L * spatialWidth (κ j)⌋₊ := by
    apply eventually_all.mpr
    exact fun i => inside hl (lt_add_of_le_of_pos
      ((hD (Set.mem_range_self i)).trans (le_max_left _ _)) zero_lt_one)
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  apply le_of_tendsto ht.abs
  filter_upwards [hl.positive,hl.large.eventually (h L hL ε hε),
    inside hl (max_lt_iff.mp hp).1,inside hl (max_lt_iff.mp hp).2,hz]
    with j hn hm ha hb hj
  exact (discrete_bound hn hm ha hb hab.le s v x hx hj).trans
    (mul_div_cancel_right₀ _ (pow_ne_zero _ (beta_pos _).ne')).le

theorem SmallMixed.mean_test (h : SmallMixed ρ) (hρ : StationarySlopes ρ)
    (hl : Converges ρ κ A W σ ν) : Mixing.MeanTest σ :=
  (h.max_test hρ hl).mean_test (Mixing.regular hρ hl)

end
end KPZ.Brownian
