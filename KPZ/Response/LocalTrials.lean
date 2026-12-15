module

public import KPZ.Response.TrialRates
public import KPZ.Response.RelativeExchange
public import KPZ.Superlinear.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Coordinates.Shell

theorem Experiment.Admissible.widen {n : ℝ≥0} {e : Experiment} {a g : ℝ} (hn : 1 ≤ (n:ℝ))
    (ha : a ≤ 1) (h : e.Admissible ⌊(n:ℝ)^a*spatialWidth n⌋₊ g) :
    e.Admissible ⌊(n:ℝ)^2⌋₊ g := by
  have hw := spatialWidth_pos (NNReal.coe_pos.mp (zero_lt_one.trans_le hn))
  have hh : ⌊(n:ℝ)^a*spatialWidth n⌋₊ ≤ ⌊(n:ℝ)^2⌋₊ := by
    refine Nat.floor_mono (le_trans ?_ (show (n:ℝ)^1*n = (n:ℝ)^2 by ring).le)
    have h₀ := rpow_le_rpow_of_exponent_le hn ha
    rw [rpow_one] at h₀
    rw [pow_one]
    exact mul_le_mul h₀ (spatialWidth_le n) hw.le n.coe_nonneg
  have hs : window 0 ⌊(n:ℝ)^a*spatialWidth n⌋₊ ⊆ window 0 ⌊(n:ℝ)^2⌋₊ :=
    fun _ hi => mem_window.mpr ((mem_window.mp hi).trans hh)
  exact ⟨hs h.1,fun i hi => ⟨hs (h.2 i hi).1,(h.2 i hi).2⟩⟩

/-- Passage from the geometric estimates at individual radii to the
paired trials with polynomial errors. -/
theorem LocalExchange.trials {ζ : ℝ} (h : LocalExchange ζ)
    (hc : Fields.CenteredTail) (hζ : ζ ≤ 1) : ExchangeTrials ζ := by
  obtain ⟨b₀,hb₀,hd⟩ := Truncation.integrated Fields.angular_contraction hc
    Fields.beta_growth Fields.superlinear_loss
  obtain ⟨b,⟨p,hp⟩,hb⟩ := (h.and (eventually_ge_atTop b₀)).exists
  obtain ⟨B,hB,hdp,hr⟩ := p.block
  have hl := p.lower_pos
  refine ⟨p.a,p.lower/(12*B),p.d,p.coefficient,p.C,p.r,p.a_pos,by positivity,p.d_pos,
    p.coefficient_pos,p.C_pos,p.r_pos,?_⟩
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have ht' := tendsto_log_atTop.comp ht
  filter_upwards [hp,hd 4,ht.eventually_ge_atTop 1,ht'.eventually_ge_atTop 1,
    ht'.eventually_ge_atTop (12*B/p.lower)] with n hg hi hn hlog hk e f he hf
  change 1 ≤ (n:ℝ) at hn
  change 1 ≤ log (n:ℝ) at hlog
  have hN : ((n^(1+ζ) : ℝ≥0):ℝ) ≤ (n:ℝ)^2 := by
    rw [NNReal.coe_rpow,← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)
  have hw := spatialWidth_pos (NNReal.coe_pos.mp (zero_lt_one.trans_le hn))
  have hgap : 0 < (n:ℝ)^(-p.a)*spatialWidth n := by positivity
  obtain ⟨q⟩ := hg e f he hf
  have hL := (rpow_le_rpow_of_exponent_le hlog hb).trans q.large
  have hm : 12*(B:ℝ) ≤ p.lower * log n := by rw [mul_comm p.lower]; exact (div_le_iff₀ hl).mp hk
  exact q.trials (he.separated hgap) (hf.separated hgap) hn hN
    ((one_le_rpow hlog hb₀.le).trans hL) hB hdp hr hm
    (hi q.L hL _ hN e _ (he.widen hn p.a_le)) (hi q.L hL _ hN f _ (hf.widen hn p.a_le))

end Response

end
end KPZ
