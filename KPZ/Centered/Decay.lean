module

public import KPZ.PressureBlocks.DyadLines

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad Witness Real
open scoped Witness

variable {n m : ℕ} {z c C : ℝ} {w : ℤ}

private theorem meanFixed_prefix (D : Box) (hm : m ≤ n) (z : ℝ) (S U : Set ℤ) :
    meanFixed D m z S U ≤ meanFree D n z S U := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold meanFixed meanFree law
  rw [← (append_ticks _ m k).lintegral_comp (f := PressureBlocks.free z S U) .of_discrete,
    lintegral_prod _ Measurable.of_discrete.aemeasurable]
  apply lintegral_mono
  intro r
  conv_lhs =>
    rw [← show (∫⁻ _ : Rows, fixed z S U r ∂ticks (historyLaw D 1) k) = fixed z S U r by
      rw [lintegral_const,measure_univ,mul_one]]
  apply lintegral_mono
  intro q
  apply fixed_le
  intro x hx y hy a ha
  have h : Visit (r++q) S U r.length a := ⟨r,⟨[],q,rfl⟩,rfl,x,hx,y,hy,ha⟩
  exact h.weight _

theorem decay_iterate (hs : ∀ D : Box, ∀ i j : ℤ, meanFree D m z (cell w i) (cell w j) ≤
    factor (C-2*c*|(j:ℝ)-i|)) (hC : 1 ≤ C) (hc : 0 < c) (hw : 0 < w) (hz : 0 ≤ z)
    (hm : 0 < m) (hn : m ≤ n) :
    Decay n w z (2*(C+mass c)*((n:ℝ)/m)) c := by
  let k := n / m
  let r := n % m
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  have h₀ : n = r+k*m := by rw [mul_comm]; exact (Nat.mod_add_div n m).symm
  have hr : r ≤ m := (Nat.mod_lt n hm).le
  have h₁ : Decay m w z C (2*c) :=
    fun D i j => (meanFixed_le_free _ _ _ _ _).trans (hs D i j)
  have h₂ := h₁.iterate hw hz hc hk
  have hm' : 0 < (m:ℝ) := by positivity
  have hk' : (k:ℝ) ≤ (n:ℝ)/m := by
    rw [le_div_iff₀ hm']
    exact_mod_cast Nat.div_mul_le_self n m
  have h₃ : (C+mass c)*((k:ℝ)+1) ≤ 2*(C+mass c)*((n:ℝ)/m) := by
    have hu : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_left (show (k:ℝ)+1 ≤ 2*((n:ℝ)/m) by linarith)
      (show 0 ≤ C+mass c by linarith [mass_nonneg c])]
  intro D i j
  apply le_trans _ (factor_mono (sub_le_sub_right h₃ (c*|(j:ℝ)-i|)))
  rw [h₀,show (C+mass c)*((k:ℝ)+1)-c*|(j:ℝ)-i| =
    (C+(C+mass c)*k-c*|(j:ℝ)-i|)+mass c by ring]
  apply (meanFixed_append hw hz D _ _ i j).trans
  apply row_sum i hc
  intro l
  have h₄ := (meanFixed_prefix D hr z _ _).trans (hs D i l)
  apply (mul_le_mul' h₄ (h₂ D l j)).trans
  rw [← factor_add]
  apply factor_mono
  linarith only [mul_le_mul_of_nonneg_left (abs_sub_le (j:ℝ) l i) hc.le]

theorem duration_decay {α : ℝ} (A : Setup α) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, duration i ≤ n →
      ∃ w : ℤ, 0 < w ∧ Dyad.radius α i / 2 ≤ w ∧ (w:ℝ) ≤ Dyad.radius α i ∧
        Decay n w (4/amplitude α i) (C*((n:ℝ)/2^i)) c := by
  obtain ⟨C,c,hC,hc,h⟩ := A.free_decay (by norm_num : (0:ℝ) < 1/2)
  refine ⟨2*(C+mass c),c,by linarith [mass_nonneg c],hc,?_⟩
  filter_upwards [h,(radius_large A.alpha A.half).eventually_ge_atTop 2] with i h hr n hn
  let w := ⌊Dyad.radius α i⌋
  have hw : (w:ℝ) ≤ Dyad.radius α i := Int.floor_le _
  have hw' : Dyad.radius α i / 2 ≤ w := by
    unfold w
    linarith only [hr,Int.lt_floor_add_one (Dyad.radius α i)]
  have hw₀ : 0 < w := by exact_mod_cast (by linarith : 0 < (w:ℝ))
  refine ⟨w,hw₀,hw',hw,?_⟩
  rw [← cast_duration]
  exact decay_iterate (h w (by linarith) hw) hC hc hw₀ (div_nonneg (by norm_num)
    (amplitude_pos _ _).le) (duration_pos _) hn

end
end KPZ.Centered
