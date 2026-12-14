module

public import KPZ.Separation.Contraction
public import KPZ.MeshComparison
public import KPZ.Calibration.Width

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Penalty
noncomputable section

variable {f b B c y : ℝ} {R : ℕ}

theorem diagonal_error (hf : 0 < f) (hR : 1 < R) (hr : 1 < (R:ℝ)*f^2) :
    Tendsto (fun k : ℕ => √(meshError (R^k)) / f^k) atTop (𝓝 0) := by
  have h₁ : 0 < (R:ℝ) := by exact_mod_cast zero_lt_one.trans hR
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by positivity : 0 ≤ ((R:ℝ)*f^2)⁻¹) (inv_lt_one_of_one_lt₀ hr)).mul_const (log R)
  simp only [pow_one,zero_mul] at ht
  have hu := ht.sqrt
  rw [sqrt_zero] at hu
  apply hu.congr
  intro k
  have hn : 0 ≤ log (R:ℝ) := log_nonneg (by exact_mod_cast hR.le)
  have he : (k:ℝ)*((R:ℝ)*f^2)⁻¹^k * log R = meshError (R^k) / (f^k)^2 := by
    rw [meshError,Nat.cast_pow,log_pow,inv_pow,mul_pow,← pow_mul,mul_comm 2 k,pow_mul]
    field_simp
  have hv : 0 ≤ meshError (R^k) := by
    rw [meshError,Nat.cast_pow,log_pow]
    positivity
  rw [he,sqrt_div hv,sqrt_sq (by positivity)]

theorem diagonal_initial (b : ℝ) (hB : 0 < B) (hR : 1 < R) :
    ∀ᶠ k : ℕ in atTop, log (B*(1+log ((R^k:ℕ):ℝ))^2) - log b ≤ k * log 2 / 2 := by
  have hL := log_pos (show (1:ℝ) < R by exact_mod_cast hR)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hn := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul 2
  have h := (ht.const_div_atTop (log B + 2*log (1+log R) - log b)).add hn
  rw [mul_zero,add_zero] at h
  filter_upwards [eventually_ge_atTop 1,h.eventually_le_const
    (half_pos (log_pos (by norm_num : (1:ℝ) < 2)))] with k hk he
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : 0 < (k:ℝ) := by linarith
  change (log B + 2*log (1+log R) - log b)/k + 2*(log k/k) ≤ log 2/2 at he
  rw [← mul_div_assoc,← add_div,div_le_iff₀ hk'] at he
  rw [Nat.cast_pow,log_pow,log_mul hB.ne' (by positivity),log_pow]
  have hl := log_le_log (by positivity : 0 < 1+k*log R)
    (show 1+k*log R ≤ (k:ℝ)*(1+log R) by linarith)
  rw [log_mul hk'.ne' (by positivity)] at hl
  push_cast
  linarith


def PowerSeparated : Prop :=
  ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ u : ℝ, |u| ≤ 1 → a * |u| ^ B ≤ loss u

theorem power_of_geometric (hf : 0 < f) (hf' : f < 1) (hc : 0 < c) (hy : 0 < y)
    (h : ∀ᶠ k : ℕ in atTop, y*f^k ≤ loss (exp (-(c*k)))) :
    PowerSeparated := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hl := log_neg hf hf'
  have hB := div_pos (neg_pos.mpr hl) hc
  refine ⟨y*f^(N+1),-log f/c,by positivity,hB,?_⟩
  intro u hu
  have hsym : loss u = loss |u| := by
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu]
    rw [abs_of_nonpos hu,loss_even]
  rw [hsym]
  rcases (abs_nonneg u).eq_or_lt with hu₀|hu₀
  · rw [← hu₀,zero_rpow hB.ne',mul_zero,loss_zero]
  let t := -log |u| / c
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr (log_nonpos hu₀.le hu)) hc.le
  let k := N + ⌈t⌉₊
  have hk : t ≤ (k:ℝ) := (Nat.le_ceil t).trans (by unfold k; push_cast; linarith)
  have hle : exp (-(c*k)) ≤ |u| := by
    rw [← le_log_iff_exp_le hu₀]
    have := (div_le_iff₀ hc).mp hk
    linarith
  refine le_trans ?_ ((hN k (Nat.le_add_right _ _)).trans
    (loss_mono ⟨(exp_pos _).le,hle.trans hu⟩ ⟨hu₀.le,hu⟩ hle))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hy.le
  rw [rpow_def_of_pos hu₀,← exp_log hf]
  simp only [log_exp,← exp_nat_mul,← exp_add,exp_le_exp]
  have hk' : (k:ℝ) ≤ N+1+t := by
    unfold k
    push_cast
    linarith [Nat.ceil_lt_add_one ht]
  have he : log |u| * (-log f / c) = t * log f := by unfold t; ring
  rw [he]
  push_cast
  linarith [mul_le_mul_of_nonpos_right hk' hl.le]

structure PriceSequence (Λ : ℕ) (δ b C D y f : ℝ) (w β : ℕ → ℝ) : Prop
    extends PriceControl (Sharp δ w) β b C D where
  posWidth : ∀ i, 0 < w i
  monotone : Antitone w
  upper : w 0 ≤ 199/200
  level : ∀ i, Penalty.deficit Λ (w (i+1)) = y*f^i

theorem power_of_prices {δ C D : ℝ} (hδ : 0 < δ) (hf : 0 < f) (hf' : f < 1)
    (hy : 0 < y) (hB : 0 < B)
    (h : ∀ᶠ Λ : ℕ in atTop, ∃ w β, PriceSequence Λ δ b C D y f w β ∧
      β 0 ≤ B * (1 + log Λ)^2) :
    PowerSeparated := by
  obtain ⟨R,hR⟩ := exists_nat_gt (max 1 (1/f^2))
  have hR' : 1 < R := by exact_mod_cast (max_lt_iff.mp hR).1
  have hr := (div_lt_iff₀ (by positivity : 0 < f^2)).mp (max_lt_iff.mp hR).2
  have ht := tendsto_pow_atTop_atTop_of_one_lt hR'
  obtain ⟨K,hK,hk⟩ := shape_comparison (by norm_num : (199:ℝ)/200 < 1)
  obtain ⟨_,w,β,hw,_⟩ := h.exists
  have hc := exponent_pos hδ hw.factor hw.threshold
  apply power_of_geometric hf hf' hc (half_pos hy)
  have he := (diagonal_error hf hR' hr).const_mul (2*K)
  rw [mul_zero] at he
  filter_upwards [ht.eventually h,ht.eventually hk,diagonal_initial b hB hR',
    he.eventually_le_const (half_pos hy)] with k h₁ h₂ h₃ h₄
  obtain ⟨v,γ,hv,hγ⟩ := h₁
  let u := v (k+1)
  have hp : 0 < u := hv.posWidth _
  have hu : u ≤ exp (-(exponent δ C D*k)) :=
    hv.width_bound hδ hv.posWidth hv.monotone (hv.upper.trans (by norm_num)) k
      ((sub_le_sub_right (log_le_log (hv.pos _) hγ) _).trans h₃)
  have hq : u ≤ 199/200 := (hv.monotone (Nat.zero_le _)).trans hv.upper
  have hl := (abs_le.mp (h₂ u (by rwa [abs_of_pos hp]))).1
  have hz := (abs_le.mp (h₂ 0 (by norm_num))).2
  rw [profile_zero] at hz
  have hv' : Penalty.shape (R^k) 0 - Penalty.shape (R^k) u = y*f^k := hv.level _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h₄
  have hx : exp (-(exponent δ C D * k)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  apply le_trans _ (loss_mono ⟨hp.le,hu.trans hx⟩ ⟨(exp_pos _).le,hx⟩ hu)
  unfold loss
  linarith

end
end KPZ.Separation
