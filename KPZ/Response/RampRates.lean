module

public import KPZ.Response.Spread
public import KPZ.Response.ScaleGain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

namespace Diameter

variable {t S N : ℝ≥0} {X D p γ : ℝ} {n L m : ℕ}

theorem span_size (ht : 1 ≤ t) (hD : 1 ≤ D) : (span D t:ℝ) ≤ 10*D*spatialWidth t := by
  have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
  have h : 1 ≤ 9*spatialWidth t := by
    have hh := (div_le_iff₀ speed_pos).mp (spatialWidth_lower ht)
    linarith only [hh,beta_one_le t,mul_le_mul_of_nonneg_right speed_le_nine hw.le]
  apply (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hD) hw.le)).le.trans
  linarith only [h,mul_le_mul_of_nonneg_right hD hw.le]

theorem tests_fit (ht : 1 ≤ t) (htS : t ≤ S) (hD : 10*((L:ℝ)+1) ≤ D) :
    (L+1)*cellSize t ≤ 2*span D S := by
  have ht' := zero_lt_one.trans_le ht
  have hm : (cellSize t:ℝ) ≤ 10*spatialWidth t := by simpa [shell] using shell_size ht 0
  rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (L:ℝ)+1)).trans
  rw [mul_left_comm,← mul_assoc]
  apply (mul_le_mul hD (spatialWidth_mono ht' htS) (spatialWidth_pos ht').le
    (by linarith [Nat.cast_nonneg (α := ℝ) L])).trans
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold span; omega))

theorem size_bound (ht : 1 ≤ t) (hS : t ≤ S) (hD : 1 ≤ D) (hX : 4 ≤ X)
    (hDX : D ≤ X) (hn : X^8 ≤ (n:ℝ)^γ) (hγ : γ ≤ 1) (hn' : 0 < n)
    (hw : (n:ℝ)^γ * spatialWidth S ≤ 4*n*spatialWidth t)
    (hb : (n:ℝ)^γ * beta S ≤ 4*n*beta t) :
    D*beta S ≤ n*beta t ∧
    (2*((↑(2*span D S : ℕ):ℝ)/cellSize t)+5)*X^6 ≤ 45*n := by
  have hX' : 1 ≤ X := by linarith
  have hD₀ := zero_lt_one.trans_le hD
  have hx := zero_lt_one.trans_le hX'
  have ht' := zero_lt_one.trans_le ht
  have hu := spatialWidth_pos (ht'.trans_le hS)
  have h₁ : 4*D*X^6 ≤ (n:ℝ)^γ := by
    apply le_trans _ hn
    calc
      _ ≤ X*X*X^6 := mul_le_mul_of_nonneg_right (mul_le_mul hX hDX hD₀.le hx.le) (by positivity)
      _ = _ := by ring
  have h₂ : D*X^6*spatialWidth S ≤ n*spatialWidth t := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hu.le,hw]
  have h₃ : X^6 ≤ (n:ℝ) := by
    apply (pow_le_pow_right₀ hX' (by decide : 6 ≤ 8)).trans
    exact hn.trans ((rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn' : (1:ℝ) ≤ n) hγ).trans_eq (rpow_one _))
  constructor
  · have h₄ : 4*D ≤ (n:ℝ)^γ :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX')).trans h₁
    linarith only [mul_le_mul_of_nonneg_right h₄ (beta_pos S).le,hb]
  · have hm : 0 < (cellSize t:ℝ) := by exact_mod_cast cellSize_pos ht'
    have h₄ : (span D S:ℝ)/cellSize t*X^6 ≤ 10*n := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hm]
      have hu' : spatialWidth t ≤ (cellSize t:ℝ) := Nat.le_ceil _
      linarith only [mul_le_mul_of_nonneg_right (span_size (ht.trans hS) hD)
        (by positivity : 0 ≤ X^6),h₂,mul_le_mul_of_nonneg_left hu'
          (by positivity : 0 ≤ (n:ℝ))]
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    linarith only [h₄,h₃]

theorem root_bound {r ℓ : ℝ} (hx : 0 < X) (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ)
    (hh : r*X^6 ≤ 45*n) :
    √(n*r*ℓ)*X^3 ≤ √(45*ℓ)*n := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)*ℓ)]

theorem span_square (hS : 1 ≤ S) (hN : S ≤ N) (hD : 1 ≤ D) (hd : D ≤ N) :
    (span D S:ℝ) ≤ 10*(N:ℝ)^2 := by
  have h₁ := (spatialWidth_le S).trans (NNReal.coe_le_coe.mpr hN)
  have h₂ := (span_size hS hD).trans (mul_le_mul (mul_le_mul_of_nonneg_left hd
    (by norm_num : (0:ℝ) ≤ 10)) h₁ (spatialWidth_pos (zero_lt_one.trans_le hS)).le
      (by positivity))
  exact h₂.trans_eq (by ring)

theorem frequent_error (hS : 1 ≤ S) (hN : S ≤ N) (hD : 1 ≤ D) (hd : D ≤ N)
    (hX : 0 < X) (hX' : X ≤ N) (hn : 0 < n) (hm : (N:ℝ)^6 ≤ (n:ℝ)^m) :
    (2*(↑(2*span D S : ℕ):ℝ)+1)*exp (-(n:ℝ)) ≤ 41*m.factorial/X^3 := by
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hS.trans hN
  have h₀ := zero_lt_one.trans_le h₁
  have h₂ := span_square hS hN hD hd
  have h₃ : 2*(↑(2*span D S : ℕ):ℝ)+1 ≤ 41*(N:ℝ)^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h₂,one_le_pow₀ h₁ (n := 2)]
  have h₄ : (N:ℝ)^2*X^3 ≤ (N:ℝ)^6 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hX' 3) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ h₁ (by decide))
  have h₅ := (exp_neg_le (by positivity : 0 < (n:ℝ)) m).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hm)
  apply (mul_le_mul h₃ h₅ (exp_pos _).le (by positivity)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α := ℝ) m.factorial)]

def localConstant (p : ℝ) (m L : ℕ) :=
  41*m.factorial + 4*√(45*(4*(L:ℝ)+1))/p

theorem local_error (hS : 1 ≤ S) (hN : S ≤ N) (hD : 1 ≤ D) (hd : D ≤ N)
    (hX : 0 < X) (hX' : X ≤ N) (hn : 0 < n) (hm : (N:ℝ)^6 ≤ (n:ℝ)^m) (hp : 0 < p)
    (hh : (2*((↑(2*span D S : ℕ):ℝ)/cellSize t)+5)*X^6 ≤ 45*n) (L : ℕ) :
    Ramp.error t p n (2*span D S) L ≤ localConstant p m L / X^3 := by
  rw [Ramp.error,localConstant,add_div]
  refine add_le_add (frequent_error hS hN hD hd hX hX' hn hm) ?_
  have h := root_bound hX (by positivity) (by positivity : 0 ≤ 4*(L:ℝ)+1) hh
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

end Diameter

end Response

end
end KPZ
