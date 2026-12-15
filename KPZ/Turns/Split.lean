module

public import KPZ.Turns.Windows

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

theorem split (A : Setup α) (T : ℕ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (ν : ℝ) (d : ℤ), 0 < ν ∧ 0 < d ∧
      ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
      ∃ (h m : ℕ) (w : ℤ), ν*2^i ≤ (h:ℝ) ∧ h+m+h=n ∧ 0 < m ∧
        0 < w ∧ (w:ℝ) ≤ Dyad.radius α i ∧ ((d:ℝ)+3)*w ≤ m*angle α i ∧
        n*angle α i-η*Dyad.radius α i ≤ (d:ℝ)*w ∧ (d:ℝ)*w ≤ n*angle α i := by
  let ν := min 1 (min (δ/16) (η/16))
  have hν : 0 < ν := by unfold ν; positivity
  have h₀ : ν ≤ 1 := min_le_left _ _
  have h₁ : 16*ν ≤ δ := by
    linarith only [show ν ≤ δ/16 from (min_le_right _ _).trans (min_le_left _ _)]
  have h₂ : 16*ν ≤ η := by
    linarith only [show ν ≤ η/16 from (min_le_right _ _).trans (min_le_right _ _)]
  obtain ⟨d,hd⟩ := exists_int_gt ((T:ℝ)/ν)
  have hd' : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hd
  refine ⟨ν,d,hν,by exact_mod_cast hd',?_⟩
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop hν
  have hr := (radius_large A.alpha A.half).const_mul_atTop hν
  filter_upwards [ht.eventually_ge_atTop 1,hr.eventually_ge_atTop (d+3:ℝ)] with i hi hi' n hn hn'
  let t := (2:ℝ)^i
  let v := angle α i
  let W := Dyad.radius α i
  have ht : 0 < t := by unfold t; positivity
  have hv : 0 < v := angle_pos _ _
  have hW : 0 < W := Dyad.radius_pos _ _
  let h := ⌈ν*t⌉₊
  have hh : ν*t ≤ h := Nat.le_ceil _
  have hh' : (h:ℝ) ≤ 2*ν*t := by
    have hlt : (h:ℝ) < ν*t+1 := Nat.ceil_lt_add_one (by positivity)
    change 1 ≤ ν*t at hi
    linarith only [hlt,hi]
  have hn₀ : 16*ν*t ≤ n := (mul_le_mul_of_nonneg_right h₁ ht.le).trans hn
  have he : 2*h < n := by
    have hlt : 2*(h:ℝ) < n := by linarith only [hh',hn₀,mul_pos hν ht]
    exact_mod_cast hlt
  let m := n-2*h
  have hm : 0 < m := by unfold m; omega
  have hm' : h+m+h=n := by unfold m; omega
  have hm'' : (h:ℝ)+m+h=n := by exact_mod_cast hm'
  have hm₀ : (m:ℝ) ≤ T*t := by
    have hh₀ : m ≤ T*duration i := le_trans (Nat.sub_le _ _) hn'
    simpa only [Nat.cast_mul,cast_duration] using Nat.cast_le (α := ℝ) |>.mpr hh₀
  let w := ⌊m*v/((d:ℝ)+3)⌋
  have hd₀ : 0 < (d:ℝ)+3 := by positivity
  have hw : ((d:ℝ)+3)*w ≤ m*v := (le_div_iff₀' hd₀).mp (Int.floor_le _)
  have hw' : m*v < ((d:ℝ)+3)*(w+1) := (div_lt_iff₀' hd₀).mp (Int.lt_floor_add_one _)
  have hW' : t*v=W := rfl
  have hw₁ : (w:ℝ) ≤ ν*W := by
    rw [← mul_le_mul_iff_right₀ hd₀]
    apply hw.trans
    apply (mul_le_mul_of_nonneg_right hm₀ hv.le).trans
    rw [mul_assoc,hW',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [(div_lt_iff₀ hν).mp hd,hν]) hW.le
  have hw₂ : n*v-8*ν*W ≤ (d:ℝ)*w := by
    change (d:ℝ)+3 ≤ ν*W at hi'
    linarith only [mul_le_mul_of_nonneg_right hh' hv.le,congrArg (· * v) hm'',hw',hw₁,
      hi',congrArg (ν * ·) hW']
  have hw₀ : 0 < (w:ℝ) := by
    apply pos_of_mul_pos_right _ hd'.le
    linarith only [hw₂,mul_le_mul_of_nonneg_right hn₀ hv.le,congrArg (ν * ·) hW',mul_pos hν hW]
  refine ⟨h,m,w,hh,hm',hm,by exact_mod_cast hw₀,
    hw₁.trans (mul_le_of_le_one_left hW.le h₀),hw,?_,?_⟩
  · apply le_trans _ hw₂
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) hW.le) _
  have hmn : m ≤ n := Nat.sub_le _ _
  exact (show (d:ℝ)*w ≤ m*v by linarith only [hw,hw₀]).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hv.le)

end
end KPZ.Turns
