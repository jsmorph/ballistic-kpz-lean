module

public import KPZ.Response.Unfavorable.Cell

@[expose] public section

namespace KPZ.Response.Unfavorable

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Force
noncomputable section

variable {t : ℝ≥0} {n : ℕ} {E B : Box} {p q : History} {H D a L M : ℝ}

theorem low_append (hp : p ∈ low E E L) (hq : q ∈ low E E M) :
    p ++ q ∈ low E E (L + M) := by
  intro x hx w hw hi
  obtain ⟨v,u,rfl,hv,hu⟩ := Path.split hw
  rw [score_append,Nat.cast_add]
  exact add_lt_add (hp x hx _ hv hi.append.1) (hq _ hi.cut _ hu hi.append.2)

theorem low_repeat (ha : 0 ≤ a) (h : a ≤ (historyLaw B t).real (low E E L)) (hn : 1 ≤ n) :
    a^n ≤ (historyLaw B (n*t)).real (low E E (n*L)) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n _ ih =>
    rw [pow_succ,Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    refine (mul_le_mul ih h ha measureReal_nonneg).trans ?_
    rw [← measureReal_prod_prod,← (append_historyLaw B (n*t) t).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet]
    exact measureReal_mono fun _ h => low_append h.1 h.2

private theorem choose_panels (hu : BetaUpperGrowth) (ha : 0 < a) (hH : 0 < H) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ t : ℝ≥0, (n:ℝ≥0) ≤ t → H*beta t ≤ n*(a*beta (t/n)) := by
  obtain ⟨C,ε,hC,hε,hg⟩ := hu
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (H*C/a))).exists
  have hn' : (1:ℝ≥0) ≤ n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  refine ⟨n,hn,fun t ht => ?_⟩
  have hu := hg (t/n) t ((one_le_div hn₀).mpr ht) (div_le_self t.coe_nonneg hn')
  rw [NNReal.coe_div,div_div_cancel₀ (NNReal.coe_pos.mpr (hn₀.trans_le ht)).ne',
    NNReal.coe_natCast,div_le_iff₀ (beta_pos _)] at hu
  change H*C/a ≤ (n:ℝ)^(1/2:ℝ) at hs
  rw [div_le_iff₀ ha] at hs
  have hn2 := rpow_le_rpow_of_exponent_le hn₁ (sub_le_self (1/2) hε.le)
  have hq : (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/2:ℝ) = n := by
    rw [← rpow_add (zero_lt_one.trans_le hn₁),add_halves,rpow_one]
  have hl : H*C*(n:ℝ)^(1/2-ε) ≤ n*a := by
    apply (mul_le_mul hs hn2 (by positivity) (by positivity)).trans_eq
    rw [mul_right_comm,hq]
  exact (mul_le_mul_of_nonneg_left hu hH.le).trans
    ((show H*(C*(n:ℝ)^(1/2-ε)*beta (t/n)) = H*C*(n:ℝ)^(1/2-ε)*beta (t/n) by ring).le.trans
      ((mul_le_mul_of_nonneg_right hl (beta_pos _).le).trans_eq (mul_assoc _ _ _)))

/-- Every path remaining in a prescribed compact interval pays a fixed loss
on each panel.  The number of panels depends on the requested loss. -/
theorem confined_loss (hg : BetaGrowth) (hu : BetaUpperGrowth) (hk : LocalKernel 0.99)
    (hD : 0 < D) (hH : 0 < H) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ E, Compact t D E → ∀ B : Box,
      a ≤ (historyLaw B t).real (low E E (speed*t - H*beta t)) := by
  obtain ⟨a,ha,h⟩ := compact_loss hg hu hk
  obtain ⟨n,hn,h₁⟩ := choose_panels hu ha hH
  have hn' : (1:ℝ≥0) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn₀
  obtain ⟨b,hb,h₂⟩ := h (D*n) (by positivity)
  have ht : Tendsto (fun t : ℝ≥0 => t/n) atTop atTop := tendsto_id.atTop_div_const hn₀
  refine ⟨b^n,by positivity,?_⟩
  filter_upwards [ht.eventually h₂,eventually_ge_atTop (n:ℝ≥0)] with t hs hnt E hE B
  have he : Compact (t/n) (D*n) E := by
    intro x hx
    have hw := width_div (hn₀.trans_le hnt) hn'
    rw [NNReal.coe_natCast] at hw
    rw [mul_assoc]
    exact (hE x hx).trans (mul_le_mul_of_nonneg_left hw hD.le)
  have hh := low_repeat hb.le (hs E he E B) hn
  rw [mul_div_cancel₀ _ hn₀.ne'] at hh
  apply hh.trans (measureReal_mono ?_)
  intro p h x hx w hw hi
  apply (h x hx w hw hi).trans_le
  rw [NNReal.coe_div,NNReal.coe_natCast,mul_sub,
    show (n:ℝ)*(speed*((t:ℝ)/n)) = speed*t from by field_simp]
  exact sub_le_sub_left (h₁ _ hnt) _

end
end KPZ.Response.Unfavorable
