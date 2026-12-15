module

public import KPZ.Stationary.Order
public import KPZ.Jump.Force.Translation
public import KPZ.Reference.Deviation

@[expose] public section

namespace KPZ.Bracket

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {w : Pair} {a b c d x y z v p q r s t u ε δ B C D E K L R : ℝ}

open Drift.Parabola

theorem stable (hn : Normalized σ Q) (τ : Time) :
    ∀ᵐ w ∂(σ.prod Q : Measure Pair), Stable τ w := by
  let T : ℝ≥0 := ⟨τ.val,le_of_lt τ.property⟩
  have h (n : ℕ) : ∀ᵐ w ∂(σ.prod Q : Measure Pair),
      ∀ g : Line, LipschitzWith n g → localized τ (addDrift g w) := by
    obtain ⟨C,p,_,_,hb⟩ := hn.bounds n T
    have hu : Tendsto (fun u : ℝ => C*exp (-u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    rw [ae_iff,← measureReal_eq_zero_iff]
    refine le_antisymm (ge_of_tendsto hu ?_) measureReal_nonneg
    filter_upwards [eventually_ge_atTop 1] with u h₁
    exact (hb τ le_rfl 0 u h₁).imp (fun w hw g hg =>
      (hw g hg 0 (by simpa using (canonicalWidth_pos τ).le)).stable)
  filter_upwards [ae_all_iff.mpr h] with w hw g A hg
  obtain ⟨n,hn⟩ := exists_nat_ge A
  exact hw n g (hg.weaken hn)

def Control (τ : Time) (E y : ℝ) (w : Pair) : Prop :=
  Monge w.2 ∧ Stable τ w ∧ ∀ p : ℝ,
    |gain τ (linearDrift p) y w - τ.val*(p^2/4)| ≤ (1/8)*p^2*τ.val + E

theorem controls (hn : Normalized σ Q) :
    ∃ K s : ℝ, 0 < K ∧ ∀ (τ : Time) (y r : ℝ), 1 ≤ r →
      Except (σ.prod Q : Measure Pair) (K*exp (-r))
        (Control τ (K*canonicalHeight τ*r^s) y) := by
  obtain ⟨K,s,hK,h⟩ := Reference.payoff_tail hn.brownian hn.shape
    (by norm_num : (0:ℝ) < 1/8)
  refine ⟨K,s,hK,fun τ y r hr => ?_⟩
  have hm : MeasurePreserving (TiltLaw.move y) (σ.prod Q : Measure Pair) (σ.prod Q) :=
    (Jump.Force.recenter_law hn.brownian y).prod (hn.field.translations y 0)
  have hl : MeasurePreserving Prod.snd (σ.prod Q : Measure Pair) Q := measurePreserving_snd
  apply ((h τ r hr).pull hm).eventually
  filter_upwards [stable hn τ,hm.quasiMeasurePreserving.ae (stable hn τ),
    hl.quasiMeasurePreserving.ae hn.field.geometry] with w hw hs hg he
  refine ⟨hg.planar,hw,fun p => ?_⟩
  rw [TiltLaw.gain_translate (hw.linear p) (hs.linear p)]
  exact Reference.maximize_error τ.property (by norm_num) (by norm_num) he (hs.linear_max p)

theorem Control.price (h : Control τ E y w)
    (hx : Stationary.Maximizer τ (w.1+linearDrift p) w.2 y x) (q : ℝ) :
    gain τ (linearDrift p) y w + (q-p)*(x-y) ≤ gain τ (linearDrift q) y w := by
  have hi := ((h.2.1.linear q).maximizes y).2 (mem_range_self x)
  unfold Stationary.Maximizer at hx
  simp only [gain,addDrift,offer,ContinuousMap.add_apply,linearDrift_apply] at hi hx ⊢
  linarith only [hi,hx]

end
end KPZ.Bracket
