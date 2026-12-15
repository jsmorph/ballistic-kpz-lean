module

public import KPZ.Sharp.Retain

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Hull Panels Lower

structure Settings (ζ α A B δ h r H : ℝ) : Prop where
  level : 0 < ζ
  fraction : 0 < α
  pos : 0 < A
  spacing : 0 < h
  count : 1 ≤ r
  width : H = r*h
  cap : 3*h*A ≤ B
  rare : 3*h*A ≤ α/8*B
  many : 1 ≤ α/8*r
  ends : 6*h*A ≤ ζ/8*H
  small : δ ≤ 1
  few : δ ≤ α/8
  loss : 3*A*δ ≤ ζ/8

variable {ζ α A B δ h r H L N q Z n : ℝ}

namespace Settings

variable (s : Settings ζ α A B δ h r H)

include s

theorem positive : 0 < B :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) s.spacing) s.pos) s.cap

theorem length : 0 < H := by
  rw [s.width]
  exact mul_pos (zero_lt_one.trans_le s.count) s.spacing

theorem retained (hL : 0 ≤ L) (hz : Z ≤ δ*L)
    (hq : ζ/2*(L*H)-L*(6*h*A)-3*H*A*Z ≤ q) :
    ζ/4*(L*H) ≤ q := by
  have he := mul_le_mul_of_nonneg_left s.ends hL
  have hf := mul_le_mul_of_nonneg_left s.loss (mul_nonneg s.length.le hL)
  have hu := mul_le_mul_of_nonneg_left hz (mul_nonneg (mul_nonneg (by norm_num)
    s.length.le) s.pos.le : 0 ≤ 3*H*A)
  linarith only [he,hf,hu,hq]

theorem omitted_small (hL : 0 ≤ L) (hz : Z ≤ δ*L) (hn : L*H ≤ N) (hq : 0 ≤ q)
    (hs : q+B*n ≤ L*(3*H*A+B)+r*B*Z) : n*(2*h) ≤ α*N := by
  have hr := zero_lt_one.trans_le s.count
  have he := mul_le_mul_of_nonneg_left s.rare (mul_nonneg hL hr.le)
  have hf := mul_le_mul_of_nonneg_left s.many (mul_nonneg hL s.positive.le)
  have hu := mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_right s.few hL))
    (mul_nonneg hr.le s.positive.le)
  rw [s.width] at hs hn
  have hv : B*n ≤ 3*(α/8)*L*r*B := by linarith only [hs,hq,he,hf,hu]
  apply le_of_mul_le_mul_left _ s.positive
  have hw := mul_le_mul_of_nonneg_right hv s.spacing.le
  have hx := mul_le_mul_of_nonneg_left hn (mul_nonneg s.positive.le s.fraction.le)
  linarith only [hw,hx,show 0 ≤ B*α*L*r*h by
    have := s.positive
    have := s.fraction
    have := s.spacing
    positivity]

theorem conflict (hL : 0 < L) (hn : N ≤ 2*(L*H)) (hq : ζ/4*(L*H) ≤ q)
    (ht : q ≤ ζ/64*N+ζ/64*N+ζ/64*N) : False := by
  linarith only [hq,ht,mul_le_mul_of_nonneg_left hn s.level.le,
    mul_pos s.level (mul_pos hL s.length)]

end Settings

theorem settings (hz : 0 < ζ) (ha : 0 < α) {h : ℕ} (hh : 0 < h) :
    ∃ R ≥ (1:ℝ), ∀ A > (0:ℝ), ∀ B ≥ R*A, ∃ δ > (0:ℝ),
      ∀ᶠ m : ℕ in atTop, Settings ζ α A B δ h ((m:ℝ)+1) ((m+1:ℕ)*h:ℕ) := by
  let R : ℝ := max 1 (max (3*h:ℝ) (3*h/(α/8)))
  have hr : 3*(h:ℝ) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hr' : 3*(h:ℝ) ≤ α/8*R := by
    rw [mul_comm (α/8),← div_le_iff₀ (by positivity)]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,le_max_left _ _,?_⟩
  intro A hA B hB
  let δ := min 1 (min (α/8) (ζ/8/(3*A)))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  have hd : δ ≤ min (α/8) (ζ/8/(3*A)) := min_le_right _ _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(α/8))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6*A/(ζ/8)))] with m hm hm'
  refine ⟨hz,ha,hA,Nat.cast_pos.mpr hh,by simp,by push_cast; rfl,
    (mul_le_mul_of_nonneg_right hr hA.le).trans hB,?_,?_,?_,min_le_left _ _,
    hd.trans (min_le_left _ _),?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hr' hA.le,
      mul_le_mul_of_nonneg_left hB ha.le]
  · linarith only [ha,(div_le_iff₀ (by positivity)).mp hm]
  · push_cast
    have hv := (div_le_iff₀ (by positivity)).mp hm'
    linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg h),mul_pos hz
      (Nat.cast_pos.mpr hh)]
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact hd.trans (min_le_right _ _)

end
end KPZ.Sharp
