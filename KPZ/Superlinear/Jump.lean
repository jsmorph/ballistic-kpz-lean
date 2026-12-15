module

public import KPZ.Superlinear.Lengths

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

namespace Linear

variable (F : Linear α) {δ c s : ℝ} {d : ℤ}

theorem jump (hd : 0 < d) (hs : 0 < s) (hε : 0 < ε) (hε' : ε ≤ 1) (hc : c ≤ 1)
    (hb : F.D*c^α ≤ ε*s) (hδ : 0 < δ) :
    ∀ᶠ i in F.l, ∀ (H : ℕ) (w : ℤ), δ*2^i ≤ (H:ℝ) → H ≤ c*2^i →
      0 < w → (w:ℝ) ≤ Dyad.radius α i →
      1-3*ε ≤ (clocks H).real (offer H 0 (d*w) ((d+3*s)*amplitude α i)) := by
  obtain ⟨p,hp,h⟩ := F.trial hd hs
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (sub_lt_self (1:ℝ) hp)
  obtain ⟨u,hu,ht⟩ := times k hδ
  filter_upwards [F.eventually ht,F.eventually (wait_bound F.toSetup hs hc hb hu),h u hu]
    with i ht hv hl H w hH hH' hw hw'
  obtain ⟨n,hn,hn'⟩ := ht
  have hn₁ : n+k*n+n ≤ H := by exact_mod_cast hn'.trans hH
  have hH₁ : H ≤ duration i := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [cast_duration]
    exact hH'.trans (mul_le_of_le_one_left (by positivity) hc)
  have hn₂ : n ≤ H := by omega
  obtain ⟨D,x,y,hxy,hp⟩ := hl n w hn (hn₂.trans hH₁) hw hw'
  rw [← hxy]
  apply padded (s := s*amplitude α i) hn₁ hp hk.le hε'
  · exact fun j hj hj' => hv j (hn.trans (Nat.cast_le.mpr hj)) ((Nat.cast_le.mpr hj').trans hH')
  exact le_of_eq (by ring)

def step (α : ℝ) (i : ℕ) := ⌊Dyad.radius α i⌋

theorem step_bounds (hε : 0 < ε) :
    ∀ᶠ i in F.l, 0 < step α i ∧ (step α i:ℝ) ≤ Dyad.radius α i ∧
      (1-ε)*amplitude α i ≤ slope (F.low i)*step α i := by
  have ht := radius_large F.alpha F.half
  filter_upwards [F.eventually (ht.eventually_ge_atTop 2),
    F.eventually (ht.eventually_ge_atTop (2/ε)),F.big 1 one_pos,
    F.near (ε/2) (by positivity)] with i hi hi' hh he
  have hw := Int.floor_le (Dyad.radius α i)
  have hw' := Int.lt_floor_add_one (Dyad.radius α i)
  have hs : 0 < (step α i:ℝ) := by unfold step; linarith only [hi,hw']
  refine ⟨by exact_mod_cast hs,hw,?_⟩
  rw [one_mul] at hh
  have hp := price_pos α i
  have h₁ := (slope_mono hp hh).trans he
  have h₂ : slope (price α i) * Dyad.radius α i = amplitude α i := by
    rw [Dyad.radius,angle,slope,mul_comm ((2:ℝ)^i),← mul_assoc,
      div_mul_cancel₀ _ (width_pos hp).ne',price,div_mul_cancel₀ _ (by positivity)]
  have h₃ := mul_le_mul_of_nonneg_right h₁ (Dyad.radius_pos α i).le
  rw [h₂,mul_assoc] at h₃
  have hu := slope_pos (F.pos i)
  have hx : (1-ε/2)*Dyad.radius α i ≤ step α i := by
    unfold step
    linarith only [hw',(div_le_iff₀' hε).mp hi']
  rcases le_or_gt 1 ε with h₄|h₄
  · apply le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₄) (amplitude_pos _ _).le)
    positivity
  apply (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h₄.le)).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (show (1-ε)*(1+ε/2) ≤ 1-ε/2 by nlinarith)
    (mul_pos hu (Dyad.radius_pos _ _)).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx hu.le

end Linear

end
end KPZ.Superlinear
