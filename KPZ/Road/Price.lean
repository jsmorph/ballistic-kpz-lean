module

public import KPZ.Road.Period

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

def costs (Λ : ℕ) (f : Frame) : Set ℝ :=
  {b | ∃ (r : Rule f) (t : Rule f.flip), b = max (r.mean Λ) (t.mean Λ)}

def price (Λ : ℕ) (s : ℝ) (n : ℕ) (w : ℝ) := sInf (costs Λ (frame Λ s n w))

variable {Λ n M k : ℕ} {s w β : ℝ} {f : Frame}

theorem Rule.in_costs (r : Rule f) (Λ : ℕ) : r.mean Λ ∈ costs Λ f :=
  ⟨r,r.flip,by rw [r.mean_flip,max_self]⟩

theorem costs_nonempty (hΛ : 0 < Λ) (hs : Parameters s M) (h : Admissible M n w)
    (hf : 1000/s ≤ n*w) : (costs Λ (frame Λ s n w)).Nonempty := by
  have hr : 1 ≤ (frame Λ s n w).radius := by
    rw [div_le_iff₀ hs.positive] at hf
    change (1:ℝ) ≤ n*w*s/1000
    linarith
  exact ⟨_,(direct _ (frame_winds hΛ hs h) (frame_speed hΛ hs h) hr).in_costs Λ⟩

theorem costs_nonneg (hΛ : 0 < Λ) : (0:ℝ) ∈ lowerBounds (costs Λ f) := by
  rintro _ ⟨r,t,rfl⟩
  exact (r.mean_nonneg hΛ).trans (le_max_left _ _)

theorem price_nonneg (hΛ : 0 < Λ) (s : ℝ) (n : ℕ) (w : ℝ) : 0 ≤ price Λ s n w := by
  by_cases h : (costs Λ (frame Λ s n w)).Nonempty
  · exact le_csInf h (costs_nonneg hΛ)
  · rw [price,Set.not_nonempty_iff_eq_empty.mp h,Real.sInf_empty]

theorem price_le (hΛ : 0 < Λ) (r : Rule (frame Λ s n w)) : price Λ s n w ≤ r.mean Λ :=
  csInf_le ⟨_,costs_nonneg hΛ⟩ (r.in_costs Λ)

theorem le_price (hΛ : 0 < Λ) (hs : Parameters s M) (h : Admissible M n w)
    (hf : 1000/s ≤ n*w) (hb : ∀ r : Rule (frame Λ s n w), β ≤ r.mean Λ) :
    β ≤ price Λ s n w := by
  apply le_csInf (costs_nonempty hΛ hs h hf)
  rintro _ ⟨r,t,rfl⟩
  exact (hb r).trans (le_max_left _ _)

theorem near_price (hΛ : 0 < Λ) (hs : Parameters s M) (h : Admissible M n w)
    (hf : 1000/s ≤ n*w) (hb : price Λ s n w < β) :
    ∃ r : Rule (frame Λ s n w), r.mean Λ < β := by
  obtain ⟨_,⟨r,t,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (costs_nonempty hΛ hs h hf) hb
  exact ⟨r,(le_max_left _ _).trans_lt hu⟩

theorem price_group (hΛ : 0 < Λ) (hs : Parameters s M) (h : Admissible M n w)
    (hf : 1000/s ≤ n*w) (hk : 0 < k) :
    price Λ s (k*n) w ≤ k*price Λ s n w := by
  have hk' : 0 < (k:ℝ) := by positivity
  rw [mul_comm (k:ℝ),← div_le_iff₀ hk']
  apply le_price hΛ hs h hf
  intro r
  rw [div_le_iff₀ hk',mul_comm (r.mean Λ),← r.mean_mul Λ hk,price,frame_mul Λ hs h hk]
  exact csInf_le ⟨_,costs_nonneg hΛ⟩ ((r.mul hk).in_costs Λ)

theorem Rule.defect_cover (hΛ : 0 < Λ) :
    ∀ᵐ ω ∂inputs Λ, ∀ (f : Frame) (r : Rule f) (i j : ℤ) (m n : ℕ), i ≤ j → j+n ≤ i+m →
      r.defectAt Λ j n ω ≤ r.defectAt Λ i m ω := by
  filter_upwards [Rule.defect_simultaneous hΛ] with ω hw f r i j m n hi hj
  let a := (j-i).toNat
  have ha : i+a = j := by unfold a; omega
  have hm : m = a + (n+(m-a-n)) := by unfold a; omega
  conv_rhs => rw [hm,r.defect_add,ha,r.defect_add]
  exact le_trans (le_add_of_nonneg_right (hw _ _ _ _)) (le_add_of_nonneg_left (hw _ _ _ _))

theorem Rule.integral_short_defect (r : Rule f) (hΛ : 0 < Λ) (j : ℤ) (hm : n ≤ k*f.layers) :
    (∫ ω, r.defectAt Λ j n ω ∂inputs Λ) ≤ k*r.mean Λ := by
  rw [← r.integral_defect_multiple hΛ j k]
  apply integral_mono_ae (r.defect_regular _ _ _).2 (r.defect_regular _ _ _).2
  filter_upwards [Rule.defect_cover hΛ] with ω hw
  exact hw f r j j _ _ le_rfl (by omega)

end
end KPZ.Road
