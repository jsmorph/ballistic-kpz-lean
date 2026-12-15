module

public import KPZ.EnvelopeMarks.Resampling
public import KPZ.EnvelopeMarks.Budget

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

structure RegularAt (ξ : ℝ) (c : Constants) (t : ℝ≥0) : Prop where
  lowerξ : 1/4+20*c.P.a ≤ ξ
  upperξ : ξ ≤ 1/2
  wide : Wide t
  reach : (t:ℝ)^(1/2:ℝ) ≤ reachRate (1/2)*t
  bounded : ∀ x : ℤ, level t x ≤ t
  growth : ((t:ℝ)^(1/3-c.P.a) ≤ beta t ∧ beta t ≤ (t:ℝ)^(1/3+c.P.a))
  cone : ConeEstimate t c.P.a
  lower : ∀ v : ℝ, 1 ≤ v → LowerBound t c.C v
  absolute : ∀ u : ℝ, 1 ≤ u → ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
    (clocks t).real {ω | c.F*u^c.q*(B t x+beta t) < |Q0 t 0 x ω|} ≤ 5*exp (-u)
  second : ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
    MemLp (Q0 t 0 x) 2 (clocks t) ∧
    (∫ ω, Q0 t 0 x ω ^ 2 ∂clocks t) ≤ c.J*(B t x+beta t)^2
  uniform : ∀ A : ℝ, 1 ≤ A → Concentration t A c.P.p (strongCost t ξ) →
    ∀ D v : ℝ, 1 ≤ D → 1 ≤ v → v ≤ (t:ℝ)^c.δ →
      (clocks t).real {ω | ¬ StrongPair t D (c.K*(A*v^c.P.p)) ξ ω} ≤ c.K*D^c.r*exp (-v)

theorem regularAt (hξ : 1/4 < ξ) (hξ' : ξ ≤ 1/2) : ∃ c : Constants, ∀ᶠ t : ℝ≥0 in atTop, RegularAt ξ c t := by
  obtain ⟨R⟩ := regime_exists
  obtain ⟨F,q,hF,hq,ha⟩ := R.absolute
  obtain ⟨C,hC,hb⟩ := R.lower
  obtain ⟨K,p₀,r,δ,hK,_,hr,hδ,hu⟩ := R.weighted_uniform window_tail
  obtain ⟨J,hJ,h₂⟩ := R.second_moment
  let d := min δ ((ξ-1/4)/20)
  obtain ⟨P⟩ := powers_exist (p₀ := p₀) beta_growth hq (show 0 < d from lt_min hδ (by linarith))
  have hξ₀ : 1/4+20*P.a ≤ ξ := by linarith [P.delta.trans (min_le_right _ _)]
  obtain ⟨s,hs⟩ := eventually_atTop.1 hb
  refine ⟨⟨F,C,K,J,q,p₀,r,d,by linarith,hC,hK,hJ,hr,P⟩,?_⟩
  filter_upwards [wide_eventually,reach_scale,level_upper beta_growth,eventual_bounds P.pos,eventually_ge_atTop 1,
    R.cone P.pos (by linarith [P.small]),eventually_ge_atTop s,ha,h₂,hu]
    with t hw hr hl hg ht₀ hc ht ha h₂ hu
  refine ⟨hξ₀,hξ',hw,hr,hl,hg,hc,fun v hv t' ht' D hD => hs t' (ht.trans ht') D v hD hv,
    ha,h₂,?_⟩
  intro A hA hh D v hD hv he
  exact hu _ (strong_admissible t (by linarith : 0 ≤ ξ) (by linarith)) A P.p hA P.mesh hh
    D v hD hv (he.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast ht₀) (min_le_left _ _)))

structure Capacity (ξ : ℝ) (c : Constants) (L : ℝ) : Prop where
  large : c.C*(c.F+2+c.C)+1 ≤ c.P.gain L
  saving : 2*(2*c.K*80)^2 ≤ c.P.gain L
  timing : ∀ t : ℝ≥0, L ≤ (t:ℝ) → ((t:ℝ)^(1/3-c.P.a) ≤ beta t ∧ beta t ≤ (t:ℝ)^(1/3+c.P.a)) →
    ∀ x : ℤ, L = level t x → strongCost t ξ x < (t:ℝ)^(1/2+c.P.a) →
      ∃ n s, Split c.δ L (c.P.gain L) t x n s ∧ n = c.P.count L ∧
        (n:ℝ)^(1/3-c.P.a)*beta s ≤ beta t
  thresholds : ∀ u : ℝ, 1 ≤ u → u ≤ L^c.P.ε →
    Thresholds c.q c.P.p (c.P.gain L) u (c.P.test L u)
  probability : ∀ u : ℝ, 1 ≤ u → Exceptional L (c.P.test L u) (2*c.K) c.J c.r

theorem capacity (c : Constants) (hξ : 1/4+20*c.P.a ≤ ξ) (hξ' : ξ ≤ 1/2) :
    ∀ᶠ L : ℝ in atTop, Capacity ξ c L := by
  filter_upwards [c.P.gain_atTop.eventually_ge_atTop (c.C*(c.F+2+c.C)+1),
    c.P.gain_atTop.eventually_ge_atTop (2*(2*c.K*80)^2),split c.P hξ hξ',c.P.thresholds,
    c.P.exceptional (show 1 ≤ 2*c.K by linarith [c.hK]) c.hJ c.r] with L h₁ h₂ h₃ h₄ h₅ using ⟨h₁,h₂,h₃,h₄,h₅⟩

end
end KPZ.EnvelopeMarks
