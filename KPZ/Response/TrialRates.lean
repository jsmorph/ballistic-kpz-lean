module

public import KPZ.Response.LocalExchange

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Shell

variable {p : Parameters} {e f : Experiment} {n N : ℝ≥0} {b : ℝ} {B M : ℕ}

theorem Parameters.block (p : Parameters) :
    ∃ B : ℕ, 0 < B ∧ p.depth < B ∧
      2*exp (-(p.k*B)) ≤ exp (-p.k)/(1+p.C/p.r) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-p.k)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr p.k_pos))).const_mul 2
  rw [mul_zero] at h
  have hc := p.C_pos
  have hr := p.r_pos
  obtain ⟨B,hb,hB⟩ := ((h.eventually_le_const (show 0 < exp (-p.k)/(1+p.C/p.r) by positivity)).and
    (eventually_gt_atTop p.depth)).exists
  exact ⟨B,lt_of_le_of_lt (Nat.zero_le _) hB,hB,by rwa [← exp_nat_mul,mul_neg,mul_comm (B:ℝ)] at hb⟩

theorem Parameters.blocks (p : Parameters) (hB : 0 < B)
    (hl : 12*B ≤ p.lower*log n) (hm : p.lower*log n ≤ M) :
    8*B ≤ M ∧ p.lower/(12*B)*log n ≤ ((M/(2*B)/3 : ℕ):ℝ) := by
  have h₁ : 12 * B ≤ M := by exact_mod_cast hl.trans hm
  refine ⟨by omega,?_⟩
  let k := M/(2*B)/3
  have h₂ : M < 6*B*(k+1) := by
    unfold k
    rw [Nat.div_div_eq_div_mul,show 2*B*3 = 6*B by ring]
    exact Nat.lt_mul_div_succ _ (by omega)
  have h₃ : (M:ℝ) < 6*B*((k:ℝ)+1) := by exact_mod_cast h₂
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change p.lower*log n ≤ (k:ℝ)*(12*B)
  linarith only [hl,hm,h₃]

theorem Comparison.rare (h : Comparison p e f n N b) (hn : 1 ≤ (n:ℝ)) (B : ℕ)
    (hB : 2*exp (-(p.k*B)) ≤ exp (-p.k)/(1+p.C/p.r)) :
    Rare N (Trial.regular (h.events.trial h.a N B) (test h.R) p.r)ᶜ
      (5*((n:ℝ)^20)⁻¹) := by
  have hl := log_nonneg hn
  have h₀ := zero_lt_one.trans_le hn
  have he : exp (-20 * log (n:ℝ)) = ((n:ℝ)^20)⁻¹ := by
    rw [neg_mul,exp_neg]
    congr 1
    simpa using (exp_nat_mul (log (n:ℝ)) 20).trans (by rw [exp_log h₀])
  have h₁ : exp ((h.D:ℝ)-p.k*h.M/100) ≤ ((n:ℝ)^20)⁻¹ := by
    rw [← he,exp_le_exp]
    linarith only [h.shells,mul_le_mul_of_nonneg_left h.many p.k_pos.le,
      mul_le_mul_of_nonneg_right p.shell_rate hl]
  have h₂ : exp ((h.M:ℝ)-p.k*h.M/200) ≤ ((n:ℝ)^20)⁻¹ := by
    rw [← he,exp_le_exp]
    have hk : 0 ≤ p.k-200 := by
      have hk := p.row_rate
      by_contra! hl
      linarith only [hk,mul_lt_mul_of_pos_right hl p.lower_pos]
    linarith only [mul_le_mul_of_nonneg_left h.many hk,mul_le_mul_of_nonneg_right p.row_rate hl]
  have hr := (h.events.rows h.a h.row_measurable h.row_support h.row_fail
    p.k_pos h.tail hB).regular_rare p.C_pos.le p.r_pos p.k_pos
      (h.events.intervals_rare h.a B p.k_pos h.tail)
  exact Filter.Eventually.mono hr fun _ hc => hc.trans (by linarith only [h₁,h₂])

def Parameters.coefficient (p : Parameters) := 2*p.H^2 + 1621

theorem Parameters.coefficient_pos (p : Parameters) : 0 < p.coefficient := by
  unfold coefficient
  positivity

theorem Parameters.absorb (p : Parameters) (hn : 1 ≤ (n:ℝ)) :
    ((n:ℝ)^4)⁻¹ ≤ (n:ℝ)^(-p.d) := by
  rw [← Real.rpow_natCast,← Real.rpow_neg (by positivity : 0 ≤ (n:ℝ))]
  exact rpow_le_rpow_of_exponent_le hn (by norm_num; linarith only [p.d_le])

theorem Comparison.lost_bound (h : Comparison p e f n N b) (hn : 1 ≤ (n:ℝ))
    (hL : 1 ≤ h.L) :
    (mass e N).real h.left.goodᶜ * (mass f N).real Set.univ +
    (mass e N).real Set.univ * (mass f N).real h.right.goodᶜ +
    (6*h.L^2)^2 * (5*((n:ℝ)^20)⁻¹ * (3*(n:ℝ)^6)^2) ≤ p.coefficient * (n:ℝ)^(-p.d) := by
  have hn₀ := zero_lt_one.trans_le hn
  have h₁ := mul_le_mul h.left.lost h.right.total measureReal_nonneg
    (measureReal_nonneg.trans h.left.lost)
  have h₂ := mul_le_mul h.left.total h.right.lost measureReal_nonneg
    (measureReal_nonneg.trans h.left.total)
  have he : p.H*(n:ℝ)^(-2*p.d) * (p.H*(n:ℝ)^p.d) = p.H^2 * (n:ℝ)^(-p.d) := by
    rw [mul_mul_mul_comm,← rpow_add hn₀,show -2*p.d+p.d = -p.d by ring,sq]
  rw [he] at h₁
  rw [mul_comm (p.H*(n:ℝ)^p.d),he] at h₂
  have h₃ : (6*h.L^2)^2 * (5*((n:ℝ)^20)⁻¹ * (3*(n:ℝ)^6)^2) ≤ 1620 * (n:ℝ)^(-p.d) := by
    have hL₀ := zero_le_one.trans hL
    calc
      _ ≤ (6*(n:ℝ)^2)^2 * (5*((n:ℝ)^20)⁻¹ * (3*(n:ℝ)^6)^2) := by gcongr; exact h.small
      _ = 1620 * ((n:ℝ)^4)⁻¹ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (p.absorb hn) (by norm_num)
  unfold Parameters.coefficient
  linarith only [h₁,h₂,h₃,show 0 ≤ (n:ℝ)^(-p.d) by positivity]

theorem Comparison.trials (h : Comparison p e f n N b) (he : e.Separated) (hf : f.Separated)
    (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2) (hL : 1 ≤ h.L)
    (hB : 0 < B) (hd : p.depth < B)
    (hr : 2*exp (-(p.k*B)) ≤ exp (-p.k)/(1+p.C/p.r))
    (hl : 12*B ≤ p.lower*log n)
    (hx : Experiment.weightMass N (e.discarded n h.L) ≤ ENNReal.ofReal (((n:ℝ)^4)⁻¹))
    (hy : Experiment.weightMass N (f.discarded n h.L) ≤ ENNReal.ofReal (((n:ℝ)^4)⁻¹)) :
    e.HasTrials f N (p.coefficient*(n:ℝ)^(-p.d)) p.C p.r (p.lower/(12*B)*log n) := by
  have h₁ : ((n:ℝ)^4)⁻¹ ≤ p.coefficient * (n:ℝ)^(-p.d) :=
    (p.absorb hn).trans (le_mul_of_one_le_left (by positivity) (by
      unfold Parameters.coefficient
      linarith only [sq_nonneg p.H]))
  have hs := h.events.spaced h.a N (h.depth.trans_lt hd)
  obtain ⟨hm,hm'⟩ := p.blocks hB hl h.many
  exact (h.geometry B).trials he hf hn hN hL (by positivity)
    h.left.measurable h.right.measurable (fun i =>
      (h.row_measurable i).preimage (group_law N).measurable.snd)
    ((h.rare hn B hr).subset Set.inter_subset_right) hB hm hs
    (hx.trans (ENNReal.ofReal_le_ofReal h₁)) (hy.trans (ENNReal.ofReal_le_ofReal h₁))
    (h.lost_bound hn hL) hm'

end Shell

end Coordinates

end Response

end
end KPZ
