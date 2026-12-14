module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace KPZ

open Filter Topology Real
noncomputable section

theorem log_ratio_bound {x ε : ℝ} (hs : ε ≤ 1/2) (he : |x-1| ≤ ε) :
    |log x| ≤ 2*ε := by
  have hx : 1/2 ≤ x := by linarith [(abs_le.mp he).1]
  have hp : 0 < x := by linarith
  have hn := (abs_nonneg _).trans he
  have hu := log_le_sub_one_of_pos hp
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have hi : x⁻¹ - 1 ≤ 2*ε := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [(abs_le.mp he).1]
  exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp he).2]⟩

theorem doubling_limit (f : ℕ → ℝ) {C δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ᶠ n : ℕ in atTop, |f (2*n) - f n| ≤ C * (n : ℝ)^(-δ))
    (hr : ∀ m : ℕ, 0 < m → Tendsto (fun n => f (m*n) - f n) atTop (𝓝 0)) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  let q := (2 : ℝ)^(-δ)
  have hq : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.and (eventually_gt_atTop 0))
  let g (m k : ℕ) := f (m*2^k)
  have hstep (m : ℕ) (hm : N ≤ m) (k : ℕ) :
      dist (g m k) (g m (k+1)) ≤ C * (m : ℝ)^(-δ) * q^k := by
    have hmk : N ≤ m*2^k := hm.trans (Nat.le_mul_of_pos_right m (by positivity))
    rw [dist_comm, Real.dist_eq]
    unfold g q
    rw [show m*2^(k+1) = 2*(m*2^k) by ring]
    apply (hN _ hmk).1.trans
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num),mul_comm (k : ℝ),
      Real.rpow_mul_natCast (by norm_num),mul_assoc]
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q _ hq (hstep N le_rfl))
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide)
  have hbase : Tendsto (fun k : ℕ => f (2^k)) atTop (𝓝 L) := by
    have h := hL.sub ((hr N (hN N le_rfl).2).comp hp)
    rw [sub_zero] at h
    simpa [g,Function.comp_def] using h
  have hm (m : ℕ) (hm : N ≤ m) : Tendsto (g m) atTop (𝓝 L) := by
    have h := ((hr m (hN m hm).2).comp hp).add hbase
    rw [zero_add] at h
    simpa [g,Function.comp_def] using h
  have he := (((tendsto_rpow_neg_atTop hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C).div_const (1-q)
  rw [mul_zero,zero_div] at he
  refine ⟨L,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
  filter_upwards [eventually_ge_atTop N] with m hb
  simpa [g] using dist_le_of_le_geometric_of_tendsto q _ hq (hstep m hb) (hm m hb) 0

theorem response_limit (d F : ℕ → ℝ) {r C δ : ℝ}
    (hr : 0 < r) (hC : 0 < C) (hδ : 0 < δ) (hF : ∀ᶠ n in atTop, 0 < F n)
    (ha : Tendsto (fun n => d n / F n) atTop (𝓝 r))
    (hd : ∀ᶠ n in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * F n)
    (hv : ∀ m : ℕ, 0 < m → Tendsto (fun n => F (m*n) / F n) atTop (𝓝 (m : ℝ))) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun n => d n / n) atTop (𝓝 κ) ∧
      Tendsto (fun n => F n / n) atTop (𝓝 (κ/r)) := by
  let u (n : ℕ) := d n / n
  have hp : ∀ᶠ n in atTop, 0 < F n ∧ 0 < d n ∧ 0 < u n ∧ r * F n ≤ 2 * d n := by
    filter_upwards [hF,ha.eventually_const_lt (half_lt_self hr),
      eventually_gt_atTop (0 : ℕ)] with n hf he hn
    have h := (lt_div_iff₀ hf).mp he
    have hd' : 0 < d n := (mul_pos (half_pos hr) hf).trans h
    exact ⟨hf,hd',div_pos hd' (by positivity),by linarith⟩
  have hmul (m : ℕ) (hm : 0 < m) : Tendsto (fun n : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have hlog (m : ℕ) (hm : 0 < m) :
      Tendsto (fun n => log (u (m*n)) - log (u n)) atTop (𝓝 0) := by
    have hm' : (0 : ℝ) < m := by positivity
    have ht := ((((ha.comp (hmul m hm)).div ha hr.ne').mul (hv m hm)).div_const (m : ℝ))
    rw [div_self hr.ne',one_mul,div_self hm'.ne'] at ht
    have hl := ht.log one_ne_zero
    rw [log_one] at hl
    refine hl.congr' ?_
    filter_upwards [hp, (hmul m hm).eventually hp, eventually_gt_atTop 0] with n hn hmn h
    obtain ⟨hfn,hdn,hun,_⟩ := hn
    obtain ⟨hfm,hdm,hum,_⟩ := hmn
    rw [← log_div hum.ne' hun.ne']
    congr 1
    unfold u
    simp only [Pi.div_apply,Function.comp_apply,Nat.cast_mul]
    field_simp
  have herror : ∀ᶠ n in atTop,
      |log (u (2*n)) - log (u n)| ≤ (2*(C/r)) * (n : ℝ)^(-δ) := by
    have hzero := ((tendsto_rpow_neg_atTop hδ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C/r)
    rw [mul_zero] at hzero
    filter_upwards [hp, (hmul 2 (by decide)).eventually hp, hd, eventually_gt_atTop 0,
      hzero.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn hmn he h hs
    obtain ⟨hfn,hdn,hun,hlo⟩ := hn
    rw [← log_div hmn.2.2.1.ne' hun.ne',mul_assoc]
    apply log_ratio_bound hs.le
    change |u (2*n)/u n - 1| ≤ C/r * (n : ℝ)^(-δ)
    have eq : u (2*n)/u n - 1 = (d (2*n)-2*d n)/(2*d n) := by
      unfold u
      rw [Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    rw [eq,abs_div,abs_of_pos (by positivity : 0 < 2*d n),div_le_iff₀ (by positivity)]
    apply he.trans
    convert mul_le_mul_of_nonneg_left hlo
      (by positivity : 0 ≤ C/r * (n : ℝ)^(-δ)) using 1
    field_simp
  obtain ⟨L,hL⟩ := doubling_limit (fun n => log (u n)) hδ herror hlog
  have hκ : Tendsto u atTop (𝓝 (exp L)) := ((Real.continuous_exp.tendsto _).comp hL).congr' (by
    filter_upwards [hp] with n hn using exp_log hn.2.2.1)
  refine ⟨exp L,exp_pos _,hκ,(hκ.div ha hr.ne').congr' ?_⟩
  filter_upwards [hp,eventually_gt_atTop 0] with n hn h
  obtain ⟨hf,hd',_,_⟩ := hn
  unfold u
  rw [Pi.div_apply]
  field_simp

end
end KPZ
