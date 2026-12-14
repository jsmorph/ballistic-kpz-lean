module

public import KPZ.Fields.Envelope
public import KPZ.Fields.Near

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact
open Calibration Real

variable {α d : ℝ} {m : ℕ}

theorem beta_growth (hα : 0 < α) (h : BoundedGaps (Touch α)) : BetaGrowth := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt 2 (one_lt_rpow (by norm_num : (1:ℝ) < 2) hα)
  apply beta_growth_of_grid (by norm_num : (1:ℝ≥0) < 2) (one_le_pow₀
    (by norm_num : (1:ℝ≥0) ≤ 2) (n := N)) (n+g)
  intro k
  obtain ⟨j,hj,hj',ht⟩ := hN (k+N+n) (by omega)
  rw [← pow_add,← pow_add]
  calc
    _ ≤ (2^α)^n * amplitude α (k+N) := mul_le_mul hn.le (beta_le_amplitude _ _)
      (beta_pos _).le (by positivity)
    _ ≤ amplitude α (k+N+n) := growth _ _ _
    _ ≤ amplitude α j := amplitude_mono hα.le hj
    _ = beta (2^j) := ht
    _ ≤ _ := beta_mono (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem price_comparison (hα : α ≤ 1) (h : BoundedGaps (Touch α)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i : ℕ in atTop, amplitude α i ≤ D*beta (2^i) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  refine ⟨2^g,one_le_pow₀ (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop (N+g)] with i hi
  obtain ⟨j,hj,hj',ht⟩ := hN (i-g) (by omega)
  have hj₀ : j ≤ i := by omega
  have hh := price_anti hα hj₀
  rw [price,price,div_le_div_iff₀ (by positivity) (by positivity)] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^j)
  apply hh.trans
  rw [show amplitude α j = beta (2^j) from ht,mul_comm _ (beta _),mul_assoc,← pow_add]
  exact mul_le_mul (beta_mono (by positivity) (pow_le_pow_right₀ (by norm_num) hj₀))
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (beta_pos _).le

theorem angular_of_grid {G : ℕ}
    (h : ∀ᶠ i : ℕ in atTop, 4*angularWidth (2^(i+G)) ≤ angularWidth (2^i)) :
    AngularContraction := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨2^(G+1),one_le_pow₀ (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℝ≥0)^(N+G))] with t ht
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ≥0) ≤ 2)).trans ht) (by norm_num : (1:ℝ≥0) < 2)
  have h₀ : N+G < k+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ≥0) < 2)).mp
    (ht.trans_lt hk')
  apply (mul_le_mul_of_nonneg_left (angularWidth_antitone (by positivity) hk)
    (by norm_num : (0:ℝ) ≤ 4)).trans
  have h₁ := hN (k-G) (by omega)
  rw [Nat.sub_add_cancel (show G ≤ k by omega)] at h₁
  apply h₁.trans
  have ht₀ := (show (0:ℝ≥0) < 2^(N+G) by positivity).trans_le ht
  apply angularWidth_antitone (by positivity)
  rw [div_le_iff₀ (by positivity),← pow_add,show k-G+(G+1)=k+1 by omega]
  exact hk'.le

theorem angular_contraction (hα : α ≤ 1) (hd : 0 < d)
    (h : BoundedGaps (Selected (Touch α) (depth α) d m)) : AngularContraction := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  have h₁ (i : ℕ) (hi : N ≤ i) :
      exp d * angularWidth (2^(i+(g+m))) ≤ angularWidth (2^i) := by
    obtain ⟨j,hj,hj',ht,hw⟩ := hN _ hi
    have he : exp d * angle α (j+m) ≤ angle α j := by
      rw [← le_div_iff₀ (angle_pos _ _),
        ← le_log_iff_exp_le (div_pos (angle_pos _ _) (angle_pos _ _)),
        log_div (angle_pos _ _).ne' (angle_pos _ _).ne']
      unfold depth at hw
      linarith
    rw [ht.angle_eq] at he
    apply le_trans _ (he.trans
      (angularWidth_antitone (by positivity) (pow_le_pow_right₀ (by norm_num) hj)))
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (angular_le α _).trans (angle_anti hα (by omega))
  have h₂ (i : ℕ) (hi : N ≤ i) (n : ℕ) :
      exp d ^ n * angularWidth (2^(i+n*(g+m))) ≤ angularWidth (2^i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,mul_assoc,Nat.succ_mul,← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left (h₁ _ (by omega)) (by positivity)).trans ih
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt 4 (one_lt_exp_iff.mpr hd)
  apply angular_of_grid (G := n*(g+m))
  filter_upwards [eventually_ge_atTop N] with i hi
  exact (mul_le_mul_of_nonneg_right hn.le (angularWidth_pos (by positivity)).le).trans (h₂ _ hi n)


def Turns (α : ℝ) : Prop :=
  ∃ (J : ℕ) (b : ℝ), 0 < J ∧ 0 < b ∧
    ∀ᶠ i : ℕ in atTop, Touch α i → (1+b)*angle α (i+J) ≤ angle α (i-J)

def Initial (α η : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, c*((2:ℝ)^i)^η ≤ amplitude α i

def BandGrowth (α κ : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ m : ℕ, 0 < m →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, Touch α i →
      angle α (i+m) ≤ γ * angle α i → ∀ n : ℕ, n ≤ i →
      c*((2:ℝ)^n)^κ * amplitude α i ≤ amplitude α (i+n)

theorem regularity {η κ : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (hη : α < η) (hk : α < κ)
    (hi : Initial α η) (ht : Turns α) (hb : BandGrowth α κ) :
    BetaGrowth ∧ AngularContraction ∧
      ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i : ℕ in atTop, amplitude α i ≤ D*beta (2^i) := by
  obtain ⟨γ,hγ,hγ',hb⟩ := hb
  obtain ⟨J,b,hJ,hb₀,ht⟩ := ht
  obtain ⟨a,ha,hi⟩ := hi
  have h₀ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ : (1:ℝ) < 1+b := by linarith
  have hd := neg_pos.mpr (log_neg hγ hγ')
  let r := ((min η κ - α)*log 2)/2
  have hr : 0 < r := half_pos (mul_pos (sub_pos.mpr (lt_min hη hk)) h₀)
  have hu : ∀ᶠ i : ℕ in atTop, Touch α i →
      depth α (i-J) + log (1+b) ≤ depth α (i+J) := by
    filter_upwards [ht] with i h hc
    have hl := log_le_log (mul_pos (zero_lt_one.trans h₁) (angle_pos _ _)) (h hc)
    rw [log_mul (by positivity) (angle_pos _ _).ne'] at hl
    unfold depth
    linarith
  have hinit : ∃ B, ∀ᶠ i : ℕ in atTop, 2*r*i ≤ excess α i + B := by
    refine ⟨-log a,?_⟩
    filter_upwards [hi] with i hi
    have hl := log_le_log (by positivity) hi
    rw [log_mul ha.ne' (by positivity),log_rpow (by positivity),log_pow] at hl
    unfold excess r
    linarith only [hl,mul_le_mul_of_nonneg_right (min_le_left η κ)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) h₀.le)]
  have hband : ∀ m : ℕ, 0 < m → ∃ B, ∀ᶠ i : ℕ in atTop,
      Selected (Touch α) (depth α) (-log γ) m i → ∀ n : ℕ, n ≤ i →
        excess α i + 2*r*n ≤ excess α (i+n) + B := by
    intro m hm
    obtain ⟨c,hc,h⟩ := hb m hm
    refine ⟨-log c,?_⟩
    filter_upwards [h] with i h hh n hn
    have hd' : angle α (i+m) ≤ γ * angle α i := by
      rw [← log_le_log_iff (angle_pos _ _) (mul_pos hγ (angle_pos _ _)),
        log_mul hγ.ne' (angle_pos _ _).ne']
      unfold Selected depth at hh
      linarith only [hh.2]
    have hl := log_le_log (mul_pos (by positivity) (amplitude_pos _ _)) (h hh.1 hd' n hn)
    rw [log_mul (by positivity) (amplitude_pos _ _).ne',log_mul hc.ne' (by positivity),
      log_rpow (by positivity),log_pow] at hl
    unfold excess r
    push_cast
    linarith only [hl,mul_le_mul_of_nonneg_right (min_le_right η κ)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h₀.le)]
  obtain ⟨m,_,hg⟩ := selected_gaps (excess_step hα.le hα') touch_of_rise
    (depth_mono hα') hd hJ (log_pos h₁) hu hr hinit hband
  have hs : BoundedGaps (Touch α) := by
    obtain ⟨G,hG⟩ := hg
    refine ⟨G,?_⟩
    filter_upwards [hG] with i h
    obtain ⟨j,hj,hj',h⟩ := h
    exact ⟨j,hj,hj',h.1⟩
  exact ⟨beta_growth hα hs,angular_contraction hα' hd hg,price_comparison hα' hs⟩

end Contact

end
end KPZ.Fields
