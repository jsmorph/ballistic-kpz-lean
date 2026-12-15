module

public import KPZ.Fields.MeanOrder
public import KPZ.PressureBlocks.Dyad

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Fields Real

variable {s t : ℝ≥0} {x y : ℤ} {ω η : Slice}

theorem score0_wait (x y : ℤ) (ω η : Slice)
    (hd : FiniteDepth (join (ω,η)) x) :
    score0 x y ω ≤ score0 x y (join (ω,η)) := by
  cases h : passageScore x y ω using WithBot.recBotCoe with
  | bot =>
    rw [score0,h]
    simpa using score0_nonneg x y (join (ω,η))
  | coe k =>
    obtain ⟨D,p,hp,he,hs⟩ := score_has_path h
    have hL : Leg (ω D) x y k := ⟨p,hp,he,hs.ge⟩
    have hj : Leg (join (ω,η) D) x y k := by
      simpa only [join,add_zero] using hL.append (Leg.wait (η D) y)
    obtain ⟨l,hl,hk⟩ := score_above ((Reversal.score_threshold hd).mpr ⟨D,hj⟩)
    rw [score0_eq h,score0_eq hl]
    exact Nat.cast_le.mpr hk

theorem B_wait (hst : s ≤ t) (x : ℤ) :
    B t x ≤ B s x + speed*((t:ℝ)-s) := by
  obtain ⟨r,rfl⟩ := exists_add_of_le hst
  have hj := join_clocks s r
  have h : (∫ ω, score0 0 x ω ∂clocks s) ≤ ∫ ω, score0 0 x ω ∂clocks (s+r) := by
    rw [← integral_preserving (measurePreserving_fst (ν := clocks r)) (measurable_score0 _ _),
      ← integral_preserving hj (measurable_score0 _ _)]
    apply integral_mono_ae (measurePreserving_fst.integrable_comp_of_integrable
      (score0_integrable _ _ _)) (hj.integrable_comp_of_integrable (score0_integrable _ _ _))
    filter_upwards [hj.quasiMeasurePreserving.ae (finite_depth _)] with p hp
    exact score0_wait 0 x p.1 p.2 (hp 0)
  rw [score0_mean,score0_mean,sub_zero] at h
  linarith

private def reach (x y : ℤ) : Set Slice := {ω | passageScore x y ω = ⊥}ᶜ

private theorem reachable (x y : ℤ) : MeasurableSet (reach x y) :=
  (measurable_unreachable _ _).compl

private theorem score_concat (hω : Consistent ω) (hη : Consistent η)
    (hd : FiniteDepth (join (ω,η)) 0) (x y : ℤ) :
    score0 0 x ω * (reach x y).indicator 1 η +
      (reach 0 x).indicator 1 ω * score0 x y η ≤ score0 0 y (join (ω,η)) := by
  by_cases h₀ : ω ∈ reach 0 x
  case neg =>
    have h : passageScore 0 x ω = ⊥ := not_not.mp h₀
    rw [Set.indicator_of_notMem h₀,zero_mul,add_zero,
      show score0 0 x ω = 0 by simp [score0,h],zero_mul]
    exact score0_nonneg _ _ _
  by_cases h₁ : η ∈ reach x y
  case neg =>
    have h : passageScore x y η = ⊥ := not_not.mp h₁
    rw [Set.indicator_of_notMem h₁,mul_zero,zero_add,
      show score0 x y η = 0 by simp [score0,h],mul_zero]
    exact score0_nonneg _ _ _
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp (show passageScore 0 x ω ≠ ⊥ from h₀)
  obtain ⟨l,hl⟩ := WithBot.ne_bot_iff_exists.mp (show passageScore x y η ≠ ⊥ from h₁)
  obtain ⟨n,hn,he⟩ := passage_join hω hη hd hk.symm hl.symm
  rw [Set.indicator_of_mem h₀,Set.indicator_of_mem h₁,Pi.one_apply,Pi.one_apply,mul_one,
    one_mul,score0_eq hk.symm,score0_eq hl.symm,score0_eq hn,← Nat.cast_add]
  exact Nat.cast_le.mpr he

private theorem mean_concat (t : ℝ≥0) (x y : ℤ) :
    (speed*t-B t x) * (clocks t).real (reach x y) +
      (clocks t).real (reach 0 x) * (speed*t-B t (y-x)) ≤ speed*(↑(t+t):ℝ) - B (t+t) y := by
  have hr (i j : ℤ) : Integrable ((reach i j).indicator (1 : Slice → ℝ)) (clocks t) :=
    (integrable_const (1:ℝ)).indicator (reachable _ _)
  have hj := join_clocks t t
  have h := (score0_integrable t 0 x).mul_prod (hr x y)
  have k := (hr 0 x).mul_prod (score0_integrable t x y)
  have hu : (∫ p, score0 0 x p.1 * (reach x y).indicator 1 p.2 +
      (reach 0 x).indicator 1 p.1 * score0 x y p.2 ∂(clocks t).prod (clocks t)) ≤
      ∫ p, score0 0 y (join p) ∂(clocks t).prod (clocks t) := by
    apply integral_mono_ae (h.add k) (hj.integrable_comp_of_integrable
      (score0_integrable _ _ _))
    filter_upwards [(measurePreserving_fst (ν := clocks t)).quasiMeasurePreserving.ae (clocks_consistent t),
      (measurePreserving_snd (μ := clocks t)).quasiMeasurePreserving.ae (clocks_consistent t),
      hj.quasiMeasurePreserving.ae (finite_depth _)] with p hp hq hd
    exact score_concat hp hq (hd 0) x y
  rw [integral_add h k,integral_prod_mul,integral_prod_mul,integral_indicator_one (reachable x y),
    integral_indicator_one (reachable 0 x),integral_preserving hj (measurable_score0 _ _),
    score0_mean,score0_mean,score0_mean,sub_zero,sub_zero] at hu
  exact hu

theorem mean_double : ∀ᶠ t : ℝ≥0 in atTop, ∀ x y : ℤ,
    |(x:ℝ)| ≤ t/2 → |(y:ℝ)-x| ≤ t/2 →
      B (t+t) y ≤ B t x + B t (y-x) + 1 := by
  let q := (1/2:ℝ)
  have hq : q < 1 := by norm_num [q]
  have hp := reachRate_pos hq
  filter_upwards [linear_exp_decay (2*speed) 0 hp,eventually_gt_atTop 0] with t h ht x y hx hy
  have h₀ := mean_concat t x y
  have he : exp (-(reachRate q/2)*(t:ℝ)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hp).le) t.coe_nonneg)
  have hu (a b z : ℤ) (hab : |(b:ℝ)-a| ≤ q*t) :
      (speed*t-B t z)*(clocks t).real (reach a b) ≥
        speed*t-B t z - speed*t*exp (-(reachRate q)*t) := by
    rw [reach,measureReal_compl (measurable_unreachable _ _),probReal_univ]
    linarith only [mul_le_mul (sub_le_self (speed*t) (B_nonneg t z))
      (inaccessible_le ht hq hab) measureReal_nonneg (mul_nonneg speed_pos.le t.coe_nonneg)]
  rw [NNReal.coe_add] at h₀
  have h₁ := hu x y x (by unfold q;linarith)
  have h₂ := hu 0 x (y-x) (by unfold q;rw [Int.cast_zero,sub_zero];linarith)
  linarith only [h,h₀,h₁,h₂,he]

end
end KPZ.Centered
