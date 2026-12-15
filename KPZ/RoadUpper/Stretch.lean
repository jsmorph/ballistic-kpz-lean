module

public import KPZ.RoadUpper.Chance
public import KPZ.PressureBlocks.Sublinear

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

variable {σ v δ C L B : ℝ} {d : ℤ} {J : ℕ}

theorem stretch (A : Setup α) (hδ : 0 < δ) (hC : 1 ≤ C) :
    ∃ J : ℕ, 0 < J ∧ ∀ i : ℕ, ∀ q : ℝ, δ*price α i ≤ q → q ≤ price α i →
      2*(C+J)*amplitude α (i+J) ≤ 2^(i+J)*q ∧
      2^(i+J)*q ≤ 2^J*amplitude α (i+J) := by
  obtain ⟨M,r,hM,hr,hr',h⟩ := A.global_decay
  have hh := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul C).add
    (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le hr')).mul_const (2*M)
  simp only [pow_one,mul_zero,add_zero,zero_mul] at hh
  obtain ⟨J,hJ,h₁⟩ := ((eventually_gt_atTop (0:ℕ)).and (hh.eventually_le_const hδ)).exists
  refine ⟨J,hJ,?_⟩
  intro i q hq hq'
  have hc : 0 ≤ C+(J:ℝ) := by positivity
  have hp := price_pos α i
  constructor
  · have he : 2*(C+J)*price α (i+J) ≤ q := by
      apply le_trans (mul_le_mul_of_nonneg_left (h i J) (by positivity))
      exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h₁ hp.le]) hq
    rw [price,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm q] at he
    exact he
  rw [pow_add,mul_right_comm,mul_comm _ ((2:ℝ)^J)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [price,le_div_iff₀ (by positivity),mul_comm q] at hq'
  exact hq'.trans (amplitude_mono A.alpha.le (by omega))

theorem longer (hi : 0 < J) (hn : duration (i+J) ≤ 2*n) : duration i ≤ n := by
  have hh : 2*duration i ≤ duration (i+J) := by
    rw [duration,duration,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  omega

theorem angle_bounds (A : Setup α) (hJ : 0 < J)
    (hn : duration (i+J) ≤ 2*n) (hn' : n ≤ duration (i+J))
    (hv : δ*angle α i ≤ v) (hv' : v ≤ angle α i) (hδ : 0 < δ) :
    δ*Dyad.radius α i ≤ n*v ∧ n*v ≤ 2^J * Dyad.radius α (i+J) ∧
    n*v ≤ 2^J * Dyad.radius α i := by
  have hi := Nat.cast_le (α := ℝ) |>.mpr (longer hJ hn)
  have hk := Nat.cast_le (α := ℝ) |>.mpr hn'
  rw [cast_duration] at hi hk
  have ha := angle_pos α i
  have he : n*v ≤ 2^J * Dyad.radius α i := by
    rw [Dyad.radius,← mul_assoc,← pow_add,add_comm J i]
    exact (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hk ha.le)
  refine ⟨?_,he.trans (mul_le_mul_of_nonneg_left (radius_mono A (by omega)) (by positivity)),he⟩
  rw [Dyad.radius,mul_left_comm]
  exact mul_le_mul hi hv (mul_pos hδ ha).le (by positivity)


theorem round_radius (A : Setup α) (hL : 0 < L) (hJ : 0 < J) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, duration (i+J) ≤ 2*n →
    ∃ R : ℕ, L*Dyad.radius α (i+J) ≤ R ∧ 2^J*Dyad.radius α i ≤ R ∧
      (R:ℝ) ≤ B*Dyad.radius α i ∧ R ≤ n^2 := by
  let M := (L+1)*2^J
  have hM : 0 < M := by unfold M; positivity
  have hh : (2:ℝ)^J ≤ M := le_mul_of_one_le_left (by positivity) (by linarith)
  refine ⟨M+1,by linarith,?_⟩
  filter_upwards [(radius_large A.alpha A.half).eventually_ge_atTop 1,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop
      (M+1)] with i hi hk n hn
  have ha := angle_pos α i
  have hp := Dyad.radius_pos α i
  have hr := Nat.le_ceil (M*Dyad.radius α i)
  have hr' : (⌈M*Dyad.radius α i⌉₊:ℝ) ≤ (M+1)*Dyad.radius α i := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ M*Dyad.radius α i by positivity),hi]
  refine ⟨_,?_,(mul_le_mul_of_nonneg_right hh hp.le).trans hr,hr',?_⟩
  · refine le_trans ?_ hr
    have hv : Dyad.radius α (i+J) ≤ 2^J*Dyad.radius α i := by
      rw [Dyad.radius,Dyad.radius,← mul_assoc,← pow_add,add_comm J i]
      exact mul_le_mul_of_nonneg_left (angle_anti (A.half.trans (by norm_num))
        (show i ≤ i+J by omega)) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left hv hL.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hp.le
  have ht : (2:ℝ)^i ≤ n := by simpa using (Nat.cast_le (α := ℝ)).mpr (longer hJ hn)
  have hu := (mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^i by positivity) (angle_one α i)).trans ht
  have he := hr'.trans (mul_le_mul (hk.trans ht) hu hp.le (by positivity))
  rw [← sq] at he
  exact_mod_cast he

end
end KPZ.RoadUpper
