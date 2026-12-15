module

public import KPZ.EnvelopeBoxes.Lines
import all KPZ.BoxBounds.Rapid

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields PressureBlocks Barrier BoxBounds
noncomputable section


open scoped Witness
open Intervals

theorem rapid {T : ℝ} (hT : 0 ≤ T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {r : ℝ≥0} {m s : ℝ}, Admissible r m → 0 ≤ s →
      ∀ R : ℝ, 1 ≤ R → ∀ x y : ℤ, R * widthAt r m ≤ |(y:ℝ)-x| →
        process.real (finds s (T*r) {x} {y} (c*R*m)) ≤ C*exp (-(c*R)) := by
  obtain ⟨K,M,L,hK,hL,h⟩ := decay
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let U := T+2+N
  let V := 2*K*U
  have hU : 1 ≤ U := by unfold U; linarith
  have hUV : U ≤ V := le_mul_of_one_le_left (zero_le_one.trans hU) (by linarith)
  have hV := hU.trans hUV
  have hV' := zero_lt_one.trans_le hV
  have hL' := zero_lt_one.trans_le hL
  let c := 1/(L*V)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨exp (M+2*speed),c,exp_pos _,hc,?_⟩
  intro r m s hm hs R hR x y hxy
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast hm.base
  have hr' := zero_lt_one.trans_le hr
  have hm' := hm.one
  have hm₀ := hm.pos
  have hR' := zero_lt_one.trans_le hR
  let n := ⌈(T+1)*r⌉₊ + N
  have ht : (T+1)*r ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hn : (r:ℝ) ≤ n := (le_mul_of_one_le_left hr'.le (by linarith : 1 ≤ T+1)).trans ht
  have hU' : (n:ℝ) ≤ U*r := by
    rw [show n=⌈(T+1)*r⌉₊+N from rfl,Nat.cast_add]
    unfold U
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (T+1)*r),hr,
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) N)]
  have hn' : (n:ℝ) ≤ V*r := hU'.trans (mul_le_mul_of_nonneg_right hUV hr'.le)
  have hh : K*beta n ≤ V*m := by
    have hβ := hm.beta (T:=n) (by exact_mod_cast hn) (by simpa using hU')
    exact (mul_le_mul_of_nonneg_left hβ (zero_le_one.trans hK)).trans_eq (by unfold V; ring)
  obtain ⟨l,hl,hl',hb⟩ := hN n (Nat.le_add_left _ _) (V*m) hh
  have hw : widthAt n (V*m) ≤ V * widthAt r m := by
    have hh : (n:ℝ)/r ≤ V*m/m := by rw [mul_div_cancel_right₀ _ hm₀.ne']; exact (div_le_iff₀ hr').mpr hn'
    have hd := (width_scales (hr'.trans_le hn) hr' (mul_pos hV' hm₀) hm₀ hh).2
    rw [mul_div_cancel_right₀ _ hm₀.ne'] at hd
    exact (div_le_iff₀ hm.width_pos).mp hd
  have hd : c*R ≤ 1/l * |(y:ℝ)-x| := by
    rw [div_mul_eq_mul_div _ l,one_mul,le_div_iff₀ hl]
    refine le_trans (mul_le_mul_of_nonneg_left
      (hl'.trans (mul_le_mul_of_nonneg_left hw hL'.le)) (mul_pos hc hR').le) (le_trans ?_ hxy)
    unfold c
    rw [← mul_assoc L V (widthAt r m), mul_comm _ R, mul_assoc, ← mul_assoc (1/(L*V)),one_div,
      inv_mul_cancel₀ (by positivity),one_mul]
  have hv := speed_pos
  have hz : (1/16)/(V*m) * (c*R*m+2*speed) ≤ c*R+2*speed := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hV' hm₀)]
    have h₁ : 1 ≤ V*m := one_le_mul_of_one_le_of_one_le hV hm'
    have h₂ : m ≤ V*m := le_mul_of_one_le_left hm₀.le hV
    have h₃ := mul_pos hc hR'
    linarith [mul_le_mul_of_nonneg_left h₁ hv.le,mul_le_mul_of_nonneg_left h₂ h₃.le,
      mul_pos h₃ hm₀]
  apply (found_link hs (by linarith : T*r ≤ n) le_rfl _ _).trans
  rw [← exp_add]
  refine link_bound (exp_pos _).le fun D => ?_
  apply (crossing_bound (by positivity) (hb D x y)).trans
  exact exp_le_exp.mpr (by linarith [mul_pos hc hR'])

end

end KPZ.EnvelopeBoxes
