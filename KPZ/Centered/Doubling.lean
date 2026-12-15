module

public import KPZ.Centered.Mean

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Fields.Contact PressureBlocks.Dyad Real

variable {α : ℝ} {x : ℤ} {t : ℝ≥0} {j : ℕ}

private theorem split_displacement (x : ℤ) :
    ∃ y : ℤ, |(y:ℝ)| ≤ |(x:ℝ)|/2+1/2 ∧ |(x:ℝ)-y| ≤ |(x:ℝ)|/2+1/2 := by
  let y := x/2
  have h : 2*y ≤ x ∧ x ≤ 2*y+1 := by unfold y; omega
  have h₁ : 2*(y:ℝ) ≤ x := by exact_mod_cast h.1
  have h₂ : (x:ℝ) ≤ 2*y+1 := by exact_mod_cast h.2
  exact ⟨y,by rw [abs_le]; constructor <;> linarith [le_abs_self (x:ℝ),neg_le_abs (x:ℝ)],
    by rw [abs_le]; constructor <;> linarith [le_abs_self (x:ℝ),neg_le_abs (x:ℝ)]⟩

private theorem short_duration (A : Setup α) (hj : (4:ℝ) ≤ 2^j)
    (hw : 16 ≤ A.ρ * PressureBlocks.Dyad.radius α j)
    (ht : (2:ℝ)^j/2 ≤ t) (ht' : (t:ℝ) ≤ 2^j)
    (hx : |(x:ℝ)| ≤ (A.ρ/8)*t*angle α j+1) :
    B t x + 1 ≤ 2*(A.D+speed+1) * (t:ℝ) * price α j := by
  let n := ⌊(t:ℝ)⌋₊
  have hn : (n:ℝ) ≤ t := Nat.floor_le t.coe_nonneg
  have hn' : (t:ℝ) < n+1 := Nat.lt_floor_add_one _
  have hn₀ : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
  have hn₁ : n ≤ duration j := Nat.cast_le (α := ℝ) |>.mp
    (by rw [cast_duration]; exact hn.trans ht')
  have hp := A.rho
  have hv := speed_pos
  have hθ := angle_pos α j
  have hx' : |(x:ℝ)| ≤ A.ρ*n*angle α j := by
    unfold PressureBlocks.Dyad.radius at hw
    linarith only [hx,hw,mul_le_mul_of_nonneg_right ht (mul_pos hp hθ).le,
      mul_le_mul_of_nonneg_right
        (show (t:ℝ)/2 ≤ n by linarith) (mul_pos hp hθ).le]
  have hb := A.bound j n hn₀ hn₁ x hx'
  have he := B_wait (show (n:ℝ≥0) ≤ t by exact_mod_cast hn) x
  rw [NNReal.coe_natCast] at he
  have hd := A.D_pos
  have ha := amplitude_pos α j
  have hr : ((n:ℝ)/2^j)^α ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr (hn.trans ht')) A.alpha.le
  have hg := hb.trans (mul_le_of_le_one_right (by positivity) hr)
  have h : B t x + 1 ≤ (A.D+speed+1) * amplitude α j := by
    linarith only [he,hg,mul_pos (beta_pos n) (exp_pos 1),
      mul_lt_mul_of_pos_left hn' hv,amplitude_one α j,
      mul_le_mul_of_nonneg_left (amplitude_one α j) hv.le]
  apply h.trans
  unfold price
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (A.D+speed+1)*amplitude α j
    by positivity)]

theorem mean_at_angle (A : Setup α) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℝ≥0, (2:ℝ)^j/2 ≤ t → ∀ x : ℤ,
      |(x:ℝ)| ≤ (A.ρ/8)*t*angle α j+1 →
      B t x + 1 ≤ 2*(A.D+speed+1) * (t:ℝ) * price α j := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp mean_double
  have h₂ := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hW := (radius_large A.alpha A.half).const_mul_atTop A.rho
  filter_upwards [h₂.eventually_ge_atTop 8,h₂.eventually_ge_atTop (2*(T:ℝ)),
    hW.eventually_ge_atTop 16] with j hj hT' hw t ht x hx
  obtain ⟨n,hn⟩ := (h₂.eventually_ge_atTop (t:ℝ)).exists
  have htn : (t:ℝ) ≤ 2^n * 2^j := hn.trans (le_mul_of_one_le_right
    (by positivity) (by linarith))
  clear hn
  induction n generalizing t x with
  | zero =>
    rw [pow_zero,one_mul] at htn
    exact short_duration A (by linarith) hw ht htn hx
  | succ n ih =>
    rcases le_or_gt (t:ℝ) ((2:ℝ)^j) with hb|hb
    · exact short_duration A (by linarith) hw ht hb hx
    let s := t/2
    have hs : (s:ℝ) = t/2 := by simp [s]
    have hs' : (2:ℝ)^j/2 ≤ s := by linarith
    have hsT : T ≤ s := NNReal.coe_le_coe.mp (by linarith)
    have hsn : (s:ℝ) ≤ 2^n * 2^j := by rw [pow_succ] at htn; linarith
    obtain ⟨y,hy,hy'⟩ := split_displacement x
    have he : |(x:ℝ)|/2+1/2 ≤ (A.ρ/8)*s*angle α j+1 := by rw [hs];linarith
    have hz : |(x:ℝ)|/2+1/2 ≤ s/2 := by
      have h₀ : A.ρ * angle α j ≤ 1 :=
        (mul_le_of_le_one_left (angle_pos _ _).le A.rho_le).trans (angle_one _ _)
      linarith only [he,mul_le_mul_of_nonneg_right h₀ s.coe_nonneg,hs',hj]
    have h := hT s hsT y x (hy.trans hz) (hy'.trans hz)
    rw [show s+s=t by unfold s;exact add_halves t] at h
    have h₁ := ih s hs' y (hy.trans he) hsn
    have h₂ := ih s hs' (x-y) (by rw [Int.cast_sub];exact hy'.trans he) hsn
    rw [hs] at h₁ h₂
    linarith only [h,h₁,h₂]

end
end KPZ.Centered
