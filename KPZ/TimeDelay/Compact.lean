module

public import KPZ.TimeDelay.Sandwich

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Intervals

private theorem error_scale {C c N : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hN : 2 ≤ N)
    (hl : 1 ≤ log N) :
    2*(c*(1+C*(12*log N+log (2+N^2))^2))+speed ≤
      (2*c*(1+225*C)+speed)*log N^2 := by
  have h₁ : 2+N^2 ≤ N^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sq_nonneg N)]
  have h₂ := log_le_log (by positivity : 0 < 2+N^2) h₁
  rw [log_pow,Nat.cast_ofNat] at h₂
  have h₃ : (12*log N+log (2+N^2))^2 ≤ (15*log N)^2 := by
    have := log_nonneg (show 1 ≤ 2+N^2 by nlinarith)
    gcongr
    linarith
  have h₄ := one_le_pow₀ (n := 2) hl
  have h₅ := zero_lt_one.trans_le hC
  linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos hc h₅).le,
    mul_le_mul_of_nonneg_left h₄ hc.le,mul_le_mul_of_nonneg_left h₄ speed_pos.le]

private theorem probability {C N : ℝ} (hN : 0 < N) (h : 4*C ≤ N^2) :
    2*C*exp (-(12*log N)) + 2*C*exp (-(12*log N)) ≤ 1/N^10 := by
  rw [exp_neg,show (12:ℝ) = ↑(12:ℕ) by norm_num,exp_nat_mul,exp_log hN]
  rw [← add_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (b := N^2*N^10)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact le_of_eq (by ring)

private theorem radius {n : ℕ} {t : ℝ≥0} {b D N : ℝ}
    (hb : 0 < b) (hD : 0 ≤ D) (hN : 0 < N) (hn : 2*D/b ≤ N)
    (ht : (t:ℝ) ≤ 2*n) :
    D*N*(t:ℝ)^(2/3:ℝ) ≤ N^2*(b*(n:ℝ)^(2/3:ℝ)) := by
  have hh := rpow_le_rpow t.coe_nonneg ht (by norm_num : (0:ℝ) ≤ 2/3)
  rw [mul_rpow (by norm_num) (by positivity)] at hh
  have he : (2:ℝ)^(2/3:ℝ) ≤ 2 := rpow_le_self_of_one_le (by norm_num) (by norm_num)
  apply (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_right he (by positivity))) (mul_nonneg hD hN.le)).trans
  rw [div_le_iff₀ hb] at hn
  linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ N*(n:ℝ)^(2/3:ℝ))]

theorem compact :
    ∃ k K H : ℝ, 0 < k ∧ 0 < K ∧ 0 < H ∧ ∀ D : ℝ, 0 ≤ D →
      ∀ᶠ N : ℝ in atTop, ∀ᶠ t : ℝ≥0 in atTop,
        Except (clocks t) (1/N^10)
          (Between t (D*N*(t:ℝ)^(2/3:ℝ)) k K (H*log N^2*cubeScale t)) := by
  obtain ⟨b,c,C,k,K,hb,hc,hC,hk,hK,h⟩ := integers
  have hC' := zero_lt_one.trans_le hC
  have hv := speed_pos
  refine ⟨k/2,2*K,2*c*(1+225*C)+speed,by positivity,by positivity,by positivity,?_⟩
  intro D hD
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*D/b),
    tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (4*C)] with N hN hn hl hN'
  have hN₀ : 0 < N := by linarith
  have he := h (N^2) (12*log N) (by positivity) (by linarith)
  have hu := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hf : Tendsto (fun t : ℝ≥0 => ⌊(t:ℝ)⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hu
  have hg : Tendsto (fun t : ℝ≥0 => ⌈(t:ℝ)⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp hu
  filter_upwards [hf.eventually he,hg.eventually he,hf.eventually_ge_atTop 1] with
    t ha hd ht
  let a := ⌊(t:ℝ)⌋₊
  let d := ⌈(t:ℝ)⌉₊
  have hat : (a:ℝ) ≤ t := Nat.floor_le t.coe_nonneg
  have htd : (t:ℝ) ≤ d := Nat.le_ceil _
  have hat' : (t:ℝ) ≤ a+1 := (Nat.lt_floor_add_one _).le
  have htd' : (d:ℝ) ≤ t+1 := (Nat.ceil_lt_add_one t.coe_nonneg).le
  have ht' : (1:ℝ) ≤ a := by exact_mod_cast ht
  let E := c*(1+C*(12*log N+log (2+N^2))^2)
  let R := D*N*(t:ℝ)^(2/3:ℝ)
  have hi (n : ℕ) (hn' : a ≤ n) (hh : Except (clocks n) (2*C*exp (-(12*log N)))
      (Between n (N^2*(b*(n:ℝ)^(2/3:ℝ))) k K (c*cubeScale n*(1+C*(12*log N+log (2+N^2))^2)))) :
      Except (clocks n) (2*C*exp (-(12*log N))) (Between ((n:ℝ≥0):ℝ) R k K (E*cubeScale n)) := by
    rw [NNReal.coe_natCast,show E*cubeScale n = c*cubeScale n*(1+C*(12*log N+log (2+N^2))^2)
      by unfold E;ring]
    exact hh.imp fun _ hω => hω.smaller (radius (t := t) (n := n) hb hD hN₀ hn (by linarith [show (a:ℝ) ≤ n by exact_mod_cast hn']))
  have hh := squeeze (a := a) (t := t) (d := d) (by exact_mod_cast ht)
    (by exact_mod_cast hat) (by exact_mod_cast htd)
    (by simpa using hat') (by simpa using htd') hk.le hK.le
    (by unfold E;positivity) (hi a le_rfl ha) (hi d (Nat.cast_le.mp (hat.trans htd)) hd)
  have hx := probability hN₀ (show 4*C ≤ N^2 by nlinarith)
  apply (hh.mono hx).imp
  intro ω hω i hx j hy
  have hb' := mul_le_mul_of_nonneg_right (error_scale hC hc hN hl)
    (show 0 ≤ cubeScale t by unfold cubeScale;positivity)
  obtain ⟨h₁,h₂⟩ := hω i hx j hy
  exact ⟨(sub_le_sub_left hb' _).trans h₁,h₂.trans (add_le_add le_rfl hb')⟩

end
end KPZ.TimeDelay
