module

public import KPZ.PressureBlocks.Mass
public import KPZ.Pressure

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness Real
open scoped Witness

variable {n m k : ℕ} {w i j : ℤ} {z C b c : ℝ}

theorem RowBound.pressure_le (h : RowBound n w z 0 b) (hw : 0 < w)
    (hn : 0 < n) (hz : 0 ≤ z) : (n:ℝ)*pressure z ≤ b := by
  have he : RowBound n w z (z*0*w) b := by simpa
  have ht : Tendsto (fun k : ℕ => ((k*n:ℕ):ℝ≥0)) atTop atTop := by
    simp only [Nat.cast_mul]
    exact (tendsto_natCast_atTop_atTop (R := ℝ≥0)).atTop_mul_const (by positivity)
  have hl : (n:ℝ)*(pressure z + z*speed) ≤ z*speed*n + b := by
    apply le_of_tendsto (((logPartition_limit hz).comp ht).const_mul (n:ℝ))
    filter_upwards [eventually_gt_atTop 0] with k hk
    have h₁ : partition z (k*n:ℕ) ≤ exp (k*(z*speed*n+b)) := by
      apply le_trans _ (he.tilt_exp hw hz le_rfl k)
      apply integral_mono_ae (seed_exp_integrable _ _ hz) (tilted_exp_integrable _ _ _ hz)
      filter_upwards [finite_depth _] with ω hd
      apply exp_monotone
      apply mul_le_mul_of_nonneg_left _ hz
      obtain ⟨D,u,hu,hk⟩ := (hd 0).attained
      simpa only [tiltScore,zero_mul,add_zero,hk] using
        ((hu.le_tiltBest 0).trans ((hd 0).le_tilted 0 D))
    have h₂ := (log_le_iff_le_exp (partition_pos hz _)).mpr h₁
    change (n:ℝ)*(logPartition z (k*n:ℕ) / (↑((k*n:ℕ):ℝ≥0):ℝ)) ≤ _
    rw [NNReal.coe_natCast,Nat.cast_mul (α := ℝ),← mul_div_assoc,div_le_iff₀ (by positivity),
      logPartition]
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)]
  linarith

theorem fixed_append (hw : 0 < w) (hz : 0 ≤ z) (i j : ℤ) (r t : Rows) :
    fixed z (cell w i) (cell w j) (r++t) ≤
      ∑' l : ℤ, fixed z (cell w i) (cell w l) r * fixed z (cell w l) (cell w j) t := by
  apply fixed_le
  rintro x hx y hy k ⟨p,hp,rfl,hk⟩
  rw [List.flatten_append] at hp
  obtain ⟨q,v,rfl,hq,hv⟩ := hp.split
  rw [endpoint_append] at hy
  let l := endpoint x q / w
  have hl : endpoint x q ∈ cell w l := cell_index hw _
  have h₁ := leg_fixed z hx hl (r := r) (k := score q) ⟨q,hq,rfl,le_rfl⟩
  have h₂ := leg_fixed z hl hy (r := t) (k := score v) ⟨v,hv,rfl,le_rfl⟩
  apply le_trans _ (le_tsum _ l)
  apply le_trans _ (mul_le_mul' h₁ h₂)
  rw [gain,gain,gain,← factor_add,List.length_append,Nat.cast_add]
  rw [score_append] at hk
  have h' : (k:ℝ) ≤ (score q:ℝ)+score v := by exact_mod_cast hk
  apply factor_mono
  linarith only [mul_le_mul_of_nonneg_left h' hz]

theorem meanFixed_append (hw : 0 < w) (hz : 0 ≤ z) (D : Box) (n m : ℕ) (i j : ℤ) :
    meanFixed D (n+m) z (cell w i) (cell w j) ≤
      ∑' l : ℤ, meanFixed D n z (cell w i) (cell w l) *
        meanFixed D m z (cell w l) (cell w j) := by
  unfold meanFixed law
  rw [← (append_ticks _ n m).lintegral_comp (f := fixed z (cell w i) (cell w j)) .of_discrete,
    lintegral_prod _ Measurable.of_discrete.aemeasurable]
  apply le_trans (b := ∫⁻ r, ∫⁻ t,
    ∑' l : ℤ, fixed z (cell w i) (cell w l) r * fixed z (cell w l) (cell w j) t
      ∂ticks (historyLaw D 1) m ∂ticks (historyLaw D 1) n)
  · exact lintegral_mono fun r => lintegral_mono (fixed_append hw hz i j r)
  simp_rw [lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable),
    lintegral_const_mul _ Measurable.of_discrete,lintegral_mul_const _ Measurable.of_discrete]
  exact le_rfl


def Decay (n : ℕ) (w : ℤ) (z C c : ℝ) : Prop :=
  ∀ (D : Box) (i j : ℤ), meanFixed D n z (cell w i) (cell w j) ≤
    factor (C-c*|(j:ℝ)-i|)

theorem Decay.iterate (h : Decay n w z C (2*c)) (hw : 0 < w) (hz : 0 ≤ z)
    (hc : 0 < c) (hk : 0 < k) : Decay (k*n) w z ((C+mass c)*k) c := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [Nat.succ_eq_add_one,zero_add,one_mul,Nat.cast_one,mul_one]
    intro D i j
    apply (h D i j).trans
    apply factor_mono
    linarith [mass_nonneg c,mul_nonneg hc.le (abs_nonneg ((j:ℝ)-i))]
  | succ k hk ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    intro D i j
    rw [Nat.cast_succ,show (C+mass c)*((k:ℝ)+1)-c*|(j:ℝ)-i| =
      (C+(C+mass c)*k-c*|(j:ℝ)-i|)+mass c by ring]
    apply (meanFixed_append hw hz D _ _ i j).trans
    apply row_sum i hc
    intro l
    apply (mul_le_mul' (h D i l) (ih D l j)).trans
    rw [← factor_add]
    apply factor_mono
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_le (j:ℝ) l i) hc.le]

theorem Decay.big_entry (h : Decay n w z C (2*c)) (hw : 0 < w) (hn : 0 < n)
    (hz : 0 ≤ z) (hc : 0 < c) (hC : 1 ≤ C) (hk : 0 < k)
    (hk' : 2*mass (c/(8*(C+mass c))) < k) (hp : 1 ≤ (n:ℝ)*pressure z) :
    ∃ (D : Box) (i j : ℤ), factor ((k:ℝ)/4) <
      meanFixed D (k*n) z (cell w i) (cell w j) := by
  by_contra! hh
  let B := C+mass c
  have hB : 1 ≤ B := hC.trans (le_add_of_nonneg_right (mass_nonneg _))
  have hb : 0 < B := zero_lt_one.trans_le hB
  let a := c/(8*B)
  have ha : 0 < a := by unfold a; positivity
  have hl : RowBound (k*n) w z 0 (k/2 + mass a) := by
    intro D i
    apply row_sum i ha
    intro j
    rw [bill,zero_mul,factor_zero,one_mul]
    by_cases hd : a*|(j:ℝ)-i| ≤ k/4
    · exact (hh D i j).trans (factor_mono (by linarith))
    apply (h.iterate hw hz hc hk D i j).trans
    apply factor_mono
    change B*k - c*|(j:ℝ)-i| ≤ k/2 - a*|(j:ℝ)-i|
    have he : a*|(j:ℝ)-i| * (8*B) = c*|(j:ℝ)-i| := by unfold a; field_simp
    linarith only [he,mul_le_mul_of_nonneg_right hB
      (by positivity : 0 ≤ a*|(j:ℝ)-i|),mul_lt_mul_of_pos_right (lt_of_not_ge hd) hb,
      mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) k),Nat.cast_nonneg (α := ℝ) k]
  have hv := hl.pressure_le hw (Nat.mul_pos hk hn) hz
  rw [Nat.cast_mul] at hv
  change 2*mass a < k at hk'
  linarith only [hv,hk',mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) k)]

end
end KPZ.PressureBlocks
