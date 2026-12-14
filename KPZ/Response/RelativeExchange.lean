module

public import KPZ.Response.BulkPair
public import KPZ.Response.ScalarExchange

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

/-- Inputs to the selection argument at logarithmically many blocks.
The same bound controls the one-system discarded mass and the weighted
mass of pairs outside the opportunity-frequency event. -/
def ExchangeTrials (ζ : ℝ) : Prop :=
  ∃ a κ d D C p : ℝ, 0 < a ∧ 0 < κ ∧ 0 < d ∧ 0 < D ∧ 0 < C ∧ 0 < p ∧
    ∀ᶠ t : ℝ≥0 in atTop, ∀ e f : Experiment,
      e.Admissible ⌊(t:ℝ)^a*spatialWidth t⌋₊ ((t:ℝ)^(-a)*spatialWidth t) →
      f.Admissible ⌊(t:ℝ)^a*spatialWidth t⌋₊ ((t:ℝ)^(-a)*spatialWidth t) →
      e.HasTrials f (t^(1+ζ)) (D*(t:ℝ)^(-d)) C p (κ*log t)

def RelativeAt (N : ℝ≥0) (R : ℕ) (g ε : ℝ) : Prop :=
  ∀ e f : Experiment, e.Admissible R g → f.Admissible R g →
    |e.response N * f.merger N - e.merger N * f.response N| ≤
      ε * ((1+e.response N)*(1+f.response N))

def RelativeExchange (ζ : ℝ) : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop,
    RelativeAt (t^(1+ζ)) ⌊(t:ℝ)^a*spatialWidth t⌋₊
      ((t:ℝ)^(-a)*spatialWidth t) (C*(t:ℝ)^(-c))

variable {ζ κ c d D q : ℝ} {t : ℝ≥0} {k : ℕ}

private theorem log_decay (ht : 1 ≤ (t:ℝ)) (hq : 0 < q) (hq' : q < 1)
    (hD : 0 ≤ D) (hc : c ≤ d) (hc' : c ≤ -log q * κ) (hc'' : c ≤ κ/4)
    (hk : κ * log t ≤ k) :
    4*(D*(t:ℝ)^(-d)) + (q^k + exp (-(k:ℝ)/4)) ≤ (4*D+2)*(t:ℝ)^(-c) := by
  have h₀ := log_nonneg ht
  have hq₀ := log_neg hq hq'
  have ht₀ := zero_lt_one.trans_le ht
  have h₁ : q^k ≤ (t:ℝ)^(-c) := by
    rw [rpow_def_of_pos ht₀,← exp_log hq,← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hc' h₀,mul_le_mul_of_nonpos_right hk hq₀.le]
  have h₂ : exp (-(k:ℝ)/4) ≤ (t:ℝ)^(-c) := by
    rw [rpow_def_of_pos ht₀,exp_le_exp]
    linarith only [hk,mul_le_mul_of_nonneg_right hc'' h₀]
  have h₃ := rpow_le_rpow_of_exponent_le ht (neg_le_neg hc)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hD]

theorem ExchangeTrials.relative (h : ExchangeTrials ζ) : RelativeExchange ζ := by
  obtain ⟨a,κ,d,D,C,p,ha,hκ,hd,hD,hC,hp,h⟩ := h
  let q := (C/p)/(1+C/p)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one (by positivity : 0 < 1+C/p)).mpr (by linarith)
  let c := min d (min (-log q*κ) (κ/4))
  have hn := neg_pos.mpr (log_neg hq hq')
  have hc : 0 < c := by unfold c; positivity
  refine ⟨a,c,4*D+2,ha,hc,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t h ht
  intro e f he hf
  obtain ⟨Ω,Ω',_,_,μ,ν,w,w',n,B,k,t',hB,hk,hk',hu⟩ := h e f he hf
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht
  have hm := spatialWidth_pos ht₀
  have hg : 0 < (t:ℝ)^(-a)*spatialWidth t := by positivity
  have he' := he.separated hg
  have hf' := hf.separated hg
  have hx := Experiment.response_nonneg he' (t^(1+ζ))
  have hy := Experiment.response_nonneg hf' (t^(1+ζ))
  exact (w.comparison w' he' hf' t' hC.le hp hB hk hu).trans
    (mul_le_mul_of_nonneg_right (log_decay ht₁ hq hq' hD.le (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      hk') (by positivity))

end Response

end
end KPZ
