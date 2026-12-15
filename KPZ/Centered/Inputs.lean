module

public import KPZ.Centered.Savings

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

structure Constants where
  F : ℝ
  C : ℝ
  K : ℝ
  J : ℝ
  q : ℝ
  p₀ : ℝ
  r : ℝ
  δ : ℝ
  hF : 1 ≤ F
  hC : 1 ≤ C
  hK : 1 ≤ K
  hJ : 1 ≤ J
  hr : 1 ≤ r
  P : Powers q p₀ δ

structure Available (c : Constants) (t : ℝ≥0) : Prop where
  wide : Wide t
  reach : (t:ℝ)^(1/2:ℝ) ≤ reachRate (1/2)*t
  bounded : ∀ x : ℤ, level t x ≤ t
  growth : (t:ℝ)^(8*c.P.a) ≤ beta t
  cone : ConeEstimate t c.P.a
  lower : ∀ v : ℝ, 1 ≤ v → LowerBound t c.C v
  absolute : ∀ u : ℝ, 1 ≤ u → ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
    (clocks t).real {ω | c.F*u^c.q*(B t x+beta t) < |Q0 t 0 x ω|} ≤ 5*exp (-u)
  second : ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
    MemLp (Q0 t 0 x) 2 (clocks t) ∧
    (∫ ω, Q0 t 0 x ω ^ 2 ∂clocks t) ≤ c.J*(B t x+beta t)^2
  uniform : ∀ A : ℝ, 1 ≤ A → Concentration t A c.P.p →
    ∀ D v : ℝ, 1 ≤ D → 1 ≤ v → v ≤ (t:ℝ)^c.δ →
      (clocks t).real {ω | ¬ EveryPair t D (c.K*(A*v^c.P.p)) ω} ≤ c.K*D^c.r*exp (-v)

theorem available : ∃ c : Constants, ∀ᶠ t : ℝ≥0 in atTop, Available c t := by
  obtain ⟨R⟩ := regime_exists
  obtain ⟨F,q,hF,hq,ha⟩ := R.absolute
  obtain ⟨C,hC,hb⟩ := R.lower
  obtain ⟨K,p₀,r,δ,hK,_,hr,hδ,hu⟩ := R.uniform window_tail
  obtain ⟨J,hJ,h₂⟩ := R.second_moment
  obtain ⟨P⟩ := powers_exist (p₀ := p₀) beta_growth hq hδ
  obtain ⟨s,hs⟩ := eventually_atTop.1 hb
  refine ⟨⟨F,C,K,J,q,p₀,r,δ,by linarith,hC,hK,hJ,hr,P⟩,?_⟩
  filter_upwards [wide_eventually,reach_scale,level_upper beta_growth,P.beta_large,
    R.cone P.pos (by linarith [P.small]),eventually_ge_atTop s,ha,h₂,hu]
    with t hw hr hl hg hc ht ha h₂ hu
  exact ⟨hw,hr,hl,hg,hc,fun v hv t' ht' D hD => hs t' (ht.trans ht') D v hD hv,
    ha,h₂,fun A hA => hu A P.p hA P.mesh⟩

structure Room (c : Constants) (L : ℝ) : Prop where
  large : c.C*(c.F+2+c.C)+1 ≤ c.P.gain L
  saving : (2*c.K*80)^2 ≤ c.P.gain L
  timing : ∀ t : ℝ≥0, L ≤ (t:ℝ) → (t:ℝ)^(8*c.P.a) ≤ beta t →
    ∀ x : ℤ, L = level t x → unitCost t x < (t:ℝ)^(1/2+2*c.P.a) →
      ∃ n s, Split c.δ L (c.P.gain L) t x n s
  thresholds : ∀ u : ℝ, 1 ≤ u → u ≤ L^c.P.ε →
    Thresholds c.q c.P.p (c.P.gain L) u (c.P.test L u)
  probability : ∀ u : ℝ, 1 ≤ u → Exceptional L (c.P.test L u) c.K c.J c.r

theorem room (c : Constants) : ∀ᶠ L : ℝ in atTop, Room c L := by
  filter_upwards [c.P.gain_atTop.eventually_ge_atTop (c.C*(c.F+2+c.C)+1),
    c.P.gain_atTop.eventually_ge_atTop ((2*c.K*80)^2),c.P.split,c.P.thresholds,
    c.P.exceptional c.hK c.hJ c.r] with L h₁ h₂ h₃ h₄ h₅ using ⟨h₁,h₂,h₃,h₄,h₅⟩

end
end KPZ.Centered
