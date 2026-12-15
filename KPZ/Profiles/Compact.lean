module

public import KPZ.Profiles.Attainment
public import KPZ.Range.OneSided

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Equilibrium Fields Intervals Response
variable {ρ : ProbabilityMeasure Profile} {s t : ℝ≥0} {m n k : ℕ}
  {x y j : ℤ} {a b c₀ C A D R L p q η ε δ u v : ℝ}

open Interpolation Set
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
variable {α d h l r u₁ u₂ : ℝ} {i : ℤ} {p₀ : ℝ≥0∞} {κ : ℕ → ℕ} {ν : FieldLaw}

open scoped Intrinsic
variable {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time}

variable {p₁ : Pair} {F : Intrinsic.Passage} {f : Line}

open Comparison.Endpoint
variable {P : Sample} {w : Profile} {ω : Slice}

theorem Converges.step_width (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) :
    ∀ᶠ j in atTop, 1 ≤ spatialWidth (κ j) ∧
      W₀ τ / 2 * spatialWidth (κ j) ≤ spatialWidth (steps (κ j) τ) ∧
      spatialWidth (steps (κ j) τ) ≤ 2*W₀ τ*spatialWidth (κ j) := by
  have ht := hl.rounded τ width hl.space
  have hw := hl.width_pos τ
  filter_upwards [hl.width_large.eventually_ge_atTop 1,
    ht.eventually_lt_const (show W₀ τ < 2*W₀ τ by linarith),
    ht.eventually_const_lt (half_lt_self hw)] with j hj h₁ h₂
  have hu := zero_lt_one.trans_le hj
  exact ⟨hj,((lt_div_iff₀ hu).mp h₂).le,((div_lt_iff₀ hu).mp h₁).le⟩

theorem Converges.accessible (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time)
    (u : ℝ) (m : ℕ) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, Except (initial ρ) δ (fun P =>
      ∀ x : ℤ, |(x:ℝ)| ≤ 1 + spatialWidth (κ j)*m →
        passageScore (position (κ j) u) x (past (steps (κ j) τ) P) ≠ ⊥) := by
  let D := 1+|u|+m
  let L := max 1 (D/(W₀ τ/2))
  have hw := hl.width_pos τ
  have hL : 1 ≤ L := le_max_left _ _
  have hL' := zero_lt_one.trans_le hL
  have hd : D ≤ L*(W₀ τ/2) := (div_le_iff₀ (half_pos hw)).mp (le_max_right _ _)
  obtain ⟨A,R,_,_,h⟩ := Range.stable hL zero_lt_one hδ
  have ht := beta_div_tendsto.const_mul A
  rw [mul_zero] at ht
  have hk := (tendsto_natCast_atTop_atTop (R := ℝ≥0)).comp (hl.steps_large τ)
  filter_upwards [hl.step_width τ,hk.eventually h,hk.eventually_gt_atTop 0,
    hk.eventually (ht.eventually_lt_const speed_pos)] with j hj he hs hb
  have hu := zero_lt_one.trans_le hj.1
  have hs₀ : A*beta (steps (κ j) τ) < speed*((steps (κ j) τ : ℝ≥0):ℝ) :=
    (div_lt_iff₀ (NNReal.coe_pos.mpr hs)).mp (by rw [mul_div_assoc]; exact hb)
  have hd' : D*spatialWidth (κ j) ≤ L*spatialWidth (steps (κ j) τ) :=
    (mul_le_mul_of_nonneg_right hd hu.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hj.2.1 hL'.le)
  apply (he.pull (past_law _ _)).imp
  intro P hP x hx
  apply hP.reachable hs₀
  · refine le_trans (Intrinsic.corner_size hu (Or.inl rfl) (le_refl |u|)) ?_
    apply le_trans _ hd'
    unfold D
    linarith only [hj.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hu.le]
  · exact hx.trans (le_trans (by
      unfold D
      linarith only [hj.1,mul_nonneg (abs_nonneg u) hu.le]) hd')

theorem stationary_compact (hρ : StationarySlopes ρ)
    (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) (u : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ j in atTop, Except (initial ρ) δ (fun P =>
      restricted m (stepTime (κ j) τ) (rewind (sample (κ j) P)) (point (κ j) u) =
        output (κ j) (steps (κ j) τ) (position (κ j) u) P) := by
  obtain ⟨D,hD,h⟩ := winner hρ (half_pos hδ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (D*(2*W₀ τ)+1+|u|)] with m hm
  filter_upwards [hl.positive,(hl.steps_large τ).eventually_gt_atTop 0,
    hl.step_width τ,hl.accessible τ u m (half_pos hδ)] with j hn hk hw he
  have hr : ∀ᵐ P ∂initial ρ, Regular (slab (steps (κ j) τ) P).2 :=
    (measurePreserving_snd.comp (slab_law ρ (steps (κ j) τ))).quasiMeasurePreserving.ae
      (regular_ae _)
  have ht := h (steps (κ j) τ) (by exact_mod_cast hk) (position (κ j) u)
  apply ((ht.and he).mono (add_halves _).le).eventually
  filter_upwards [hr] with P hp ha
  apply restricted_output hn hk _
  · exact fun i hi => accessible_upper hp (ha.2 i hi) _
  obtain ⟨i,hi,hx⟩ := ha.1
  refine ⟨i,?_,winner_lower hx _⟩
  have hu := zero_lt_one.trans_le hw.1
  have h₁ : |(position (κ j) u:ℝ)| ≤ 1+spatialWidth (κ j)*|u| :=
    Intrinsic.corner_size hu (Or.inl rfl) (le_refl _)
  have h₂ := abs_add_le ((i:ℝ)-position (κ j) u) ((position (κ j) u):ℝ)
  rw [sub_add_cancel] at h₂
  linarith only [hw.1,h₁,h₂,hi,mul_le_mul_of_nonneg_right hm hu.le,
    mul_le_mul_of_nonneg_left hw.2.2 hD.le]

open Comparison.Motion Geodesics

theorem flat_compact (hl : Converges ρ κ A₀ W₀ σ ν) (τ : Time) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ j in atTop, Except (initial ρ) δ (fun P =>
      restricted m (stepTime (κ j) τ) (flatten (rewind (sample (κ j) P))) 0 =
        freeOutput (κ j) (steps (κ j) τ) P) := by
  obtain ⟨C,p,hC,_,h⟩ := localization estimates (le_refl (1:ℝ))
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at ht
  obtain ⟨r,hr,hs⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hδ)).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (C*r^p*(2*W₀ τ))] with m hm
  filter_upwards [hl.positive,(hl.steps_large τ).eventually_gt_atTop 0,hl.step_width τ]
    with j hn hk hw
  let k := steps (κ j) τ
  let shift : Sample → Timeline := fun P => timeShift (-(k:ℝ)) P.2
  have hm' : MeasurePreserving shift (initial ρ) process :=
    (timeShift_law _).comp measurePreserving_snd
  have he := ((h gridTimes countable_grid k (by exact_mod_cast hk) r hr).mono hs.le).pull hm'
  have hd : ∀ᵐ P ∂initial ρ, ∀ x, FiniteDepth (shift P (0,k)) x :=
    ((Free.law_start k).comp hm').quasiMeasurePreserving.ae (finite_depth _)
  apply he.eventually
  filter_upwards [hd] with P hP hp
  have h₀ := zero_lt_one.trans_le hw.1
  have hb : C*r^p*spatialWidth k ≤ m*spatialWidth (κ j) := by
    apply (mul_le_mul_of_nonneg_left hw.2.2 (show 0 ≤ C*r^p by positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm h₀.le
  rw [flat_restricted hn hk,Free.window_best hk h₀ (beta_pos _) (hP 0) hp hb]
  simp [freeOutput,flat,HeightMoments.free,Free.best,past,shift,timeShift,k]

end
end KPZ.Profiles
