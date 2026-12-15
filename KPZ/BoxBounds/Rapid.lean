module

public import KPZ.BoxBounds.Lines

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields PressureBlocks Barrier
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r a b A R u : ℝ} {x y : ℤ}

open scoped Witness
open Intervals

private theorem crossing_bound {D : Box} {S U : Set ℤ} {z : ℝ}
    (hz : 0 ≤ z) (hb : meanFree D n z S U ≤ factor b) :
    (law D n).real (crossing S U a) ≤ exp (b + z*a) := by
  apply (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp
  rw [ofReal_measureReal]
  apply (ENNReal.mul_le_mul_iff_right (a := factor (-(z*a)))
    (by unfold factor; positivity) ENNReal.ofReal_ne_top).mp
  change _ ≤ factor _ * factor _
  rw [← factor_add,show -(z*a)+(b+z*a)=b by ring,
    ← lintegral_indicator_const MeasurableSet.of_discrete]
  refine le_trans (lintegral_mono fun r => ?_) hb
  by_cases h : r ∈ crossing S U a
  · rw [Set.indicator_of_mem h]
    obtain ⟨m,k,hv,hk⟩ := h
    apply le_trans _ (hv.weight z)
    exact factor_mono (by nlinarith)
  rw [Set.indicator_of_notMem h]
  exact bot_le

private theorem link_bound {S U : Set ℤ} (hb : 0 ≤ b)
    (h : ∀ D : Box, (law D n).real (crossing S U a) ≤ b) :
    (grid 1 n).real (link (block 0 n S) (block 0 n U) a) ≤ b := by
  let F := fun D : Box => {ω : Sample n | Coherent ω ∧
    ∃ i j : ℕ, i ≤ j ∧ j ≤ n ∧ ∃ x ∈ S, ∃ y ∈ U, ∃ k : ℕ,
      Leg (slab i j ω D) x y k ∧ speed * ((j-i:ℕ):ℝ) - k < a}
  have hm : Monotone F := by
    rintro D E hDE ω ⟨hc,i,j,hij,hj,x,hx,y,hy,k,hl,hk⟩
    exact ⟨hc,i,j,hij,hj,x,hx,y,hy,k,hl.mono ((slab_consistent hc hij hj).sublist hDE),hk⟩
  have ha : link (block 0 n S) (block 0 n U) a ≤ᵐ[grid 1 n] ⋃ D, F D := by
    filter_upwards [coherent_ae 1 n] with ω hc
    rintro ⟨⟨i,x⟩,⟨_,hx⟩,⟨j,y⟩,⟨⟨_,hj⟩,hy⟩,hij,D,k,hl,hk⟩
    exact Set.mem_iUnion.mpr ⟨D,hc,i,j,hij,by simpa using hj,x,hx,y,hy,k,hl,by simpa only [NNReal.coe_natCast] using hk⟩
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ofReal_measureReal]
  apply (measure_mono_ae ha).trans
  rw [hm.measure_iUnion]
  refine iSup_le (fun D => ?_)
  apply le_trans _ (ENNReal.ofReal_le_ofReal (h D))
  rw [law,← (grid_slices 1 n D).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    ofReal_measureReal]
  apply measure_mono
  rintro ω ⟨_,i,j,hij,hj,x,hx,y,hy,k,hl,hk⟩
  rw [slab,collapse,slices_part (by omega)] at hl
  refine ⟨j-i,k,⟨_,?_,?_,x,hx,y,hy,hl⟩,hk⟩
  · exact ⟨(slices ω D).take i,((slices ω D).drop i).drop (j-i),
      by rw [List.append_assoc,List.take_append_drop,List.take_append_drop]⟩
  · rw [List.length_take,List.length_drop,slices_length,min_eq_left (by omega)]

theorem rapid {T : ℝ} (hT : 0 ≤ T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (A r m s : ℝ), Scale A r m → 0 ≤ s →
      ∀ R : ℝ, 1 ≤ R → ∀ x y : ℤ, R * widthAt r m ≤ |(y:ℝ)-x| →
        process.real (finds s (T*r) {x} {y} (c*R*m)) ≤ C*exp (-(c*R)) := by
  obtain ⟨M,L,hL,h⟩ := decay
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let V := T+2+N
  have hV : 1 ≤ V := by unfold V; linarith
  have hV' := zero_lt_one.trans_le hV
  have hL' := zero_lt_one.trans_le hL
  let c := 1/(L*V)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨exp (M+2*speed),c,exp_pos _,hc,?_⟩
  intro A r m s hm hs R hR x y hxy
  have hr := hm.base
  have hr' := zero_lt_one.trans_le hr
  have hm' := hm.one
  have hm₀ := hm.pos
  have hR' := zero_lt_one.trans_le hR
  let n := ⌈(T+1)*r⌉₊ + N
  have ht : (T+1)*r ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hn : r ≤ n := (le_mul_of_one_le_left hr'.le (by linarith : 1 ≤ T+1)).trans ht
  have hn' : (n:ℝ) ≤ V*r := by
    rw [show n=⌈(T+1)*r⌉₊+N from rfl,Nat.cast_add]
    unfold V
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (T+1)*r),hr,
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) N)]
  have hh : (n:ℝ)^(45/100:ℝ) ≤ V*m := by
    refine (rpow_le_rpow (Nat.cast_nonneg _) hn' (by norm_num : (0:ℝ) ≤ 45/100)).trans ?_
    rw [mul_rpow (by linarith) hr'.le]
    exact mul_le_mul (rpow_le_self_of_one_le hV (by norm_num)) hm.lower (by positivity)
      (by linarith)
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
    rw [← mul_assoc L, mul_comm _ R, mul_assoc, ← mul_assoc (1/(L*V)),one_div,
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

end KPZ.BoxBounds
