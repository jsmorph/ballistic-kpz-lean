module

public import KPZ.PressureBlocks.DyadLines

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real
open scoped Witness

namespace Dyad

variable {α : ℝ} {i : ℕ}

def Near (α : ℝ) (i : ℕ) := amplitude α i ≤ 4*beta (2^i)

theorem near_pressure (h : Near α i) (ha : 4 < amplitude α i) :
    1 ≤ (duration i:ℝ)*pressure (4/amplitude α i) := by
  have hβ : 1 < beta (2^i) := by unfold Near at h; linarith
  have hne : beta (2^i) = 1/tilt (2^i) := by
    unfold beta at hβ ⊢
    exact max_eq_right (le_of_not_ge fun hu => hβ.not_ge (max_le le_rfl hu))
  obtain ⟨hp,he⟩ := tilt_spec (show 0 < (2:ℝ≥0)^i by positivity)
  have ht : tilt (2^i) ≤ 4/amplitude α i := by
    rw [le_div_iff₀' (amplitude_pos _ _)]
    unfold Near at h
    rw [hne,← mul_div_assoc,mul_one] at h
    exact (le_div_iff₀ hp).mp h
  rw [cast_duration]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pressure_mono hp.le (hp.le.trans ht) ht)
    (by positivity : 0 ≤ (2:ℝ)^i))
  rw [he]
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]

def bin (α δ : ℝ) (i : ℕ) : ℤ := ⌈δ*radius α i⌉

theorem bin_pos {δ : ℝ} (hδ : 0 < δ) (i : ℕ) : 0 < bin α δ i :=
  Int.cast_pos (R := ℝ) |>.mp ((mul_pos hδ (radius_pos α i)).trans_le (Int.le_ceil _))

namespace Setup

variable (A : Setup α)

theorem saving_cells :
    ∃ k J : ℕ, k+2 = 2^J ∧ ∃ p : ℝ, 0 < p ∧ ∀ᶠ i : ℕ in atTop, Near α i →
      ∃ x y : ℤ, let w := bin α (A.ρ/2) i
        (w:ℝ) ≤ A.ρ*radius α i ∧ p ≤ (clocks (k*duration i:ℕ)).real
          (offers (k*duration i:ℕ) (cell w x) (cell w y) (-((4*A.D+1)*amplitude α i))) := by
  have hδ := half_pos A.rho
  obtain ⟨C,c,hC,hc,h⟩ := A.cell_decay hδ
  let M := 2*mass (c/(8*(C+mass c)))
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt
    (max (M+2) (16*(4*A.D+1)+10)) (show (1:ℝ)<2 by norm_num)
  obtain ⟨hJ₁,hJ₂⟩ := max_lt_iff.mp hJ
  have hd := A.D_pos
  have hJ₃ : 2 < (2:ℕ)^J := by exact_mod_cast (show (2:ℝ)<2^J by linarith)
  let k := 2^J-2
  have hk : 0 < k := by unfold k; omega
  have he : k+2 = 2^J := Nat.sub_add_cancel hJ₃.le
  have he' : (k:ℝ)+2 = 2^J := by exact_mod_cast he
  have hk' : M < k := by linarith
  obtain ⟨B,_,hb⟩ := A.free_bound hk (by norm_num : (0:ℝ)<8)
  refine ⟨k,J,he,testMass (k/4) B,testMass_pos _ _,?_⟩
  filter_upwards [h,hb,(amplitude_large A.alpha).eventually_gt_atTop 4,
    ((radius_large A.alpha A.half).const_mul_atTop hδ).eventually_ge_atTop 1]
    with i h hb ha hw hi
  let w := bin α (A.ρ/2) i
  have hw₀ : (A.ρ/2)*radius α i ≤ w := Int.le_ceil _
  have hw₁ : (w:ℝ) ≤ A.ρ*radius α i := by
    have hw' : (w:ℝ) < A.ρ/2*radius α i+1 := Int.ceil_lt_add_one _
    linarith
  have hw₂ : (w:ℝ) ≤ radius α i := hw₁.trans
    (mul_le_of_le_one_left (radius_pos _ _).le A.rho_le)
  have ha' := amplitude_pos α i
  obtain ⟨D,x,y,hf⟩ := (h _ hw₀ hw₂).big_entry (bin_pos hδ _) (duration_pos _)
    (by positivity) hc hC hk hk' (near_pressure hi ha)
  refine ⟨x,y,hw₁,?_⟩
  have hm := hb _ le_rfl D (cell w x) (cell w y) (Or.inl (short_cell hw₂ _))
  rw [show (8:ℝ)/amplitude α i = 2*(4/amplitude α i) by ring] at hm
  apply large_fixed (by positivity) _ hf hm
  rw [mul_neg,neg_neg,mul_left_comm,div_mul_cancel₀ _ ha'.ne']
  linarith


theorem return_saving (A : Setup α) :
    ∃ (J : ℕ) (p : ℝ), 0 < p ∧ ∀ᶠ i : ℕ in atTop, Near α i →
      p ≤ (clocks (duration (i+J):ℕ)).real
        (offer (duration (i+J):ℕ) 0 0 (-amplitude α i)) := by
  obtain ⟨k,J,hk,p,hp,h⟩ := A.saving_cells
  refine ⟨J+1,p/4*(p/4),by positivity,?_⟩
  filter_upwards [h,A.cost zero_lt_one] with i h hc hi
  obtain ⟨x,y,hw,hx⟩ := h hi
  let w := bin α (A.ρ/2) i
  let n := duration i
  let m := n+k*n+n
  let r := 2*A.D*amplitude α i
  have hc' (a b : ℤ) (hab : |(b:ℝ)-a| ≤ w) :
      1/2 ≤ (clocks n).real (offer n a b r) := by
    apply hc n (by rw [one_mul,cast_duration]) le_rfl
    rw [cast_duration,mul_assoc]
    exact hab.trans hw
  have h₁ (a) (ha : a ∈ cell w x) := hc' _ _ (Failure.cell_dist ha)
  have h₂ (b) (hb : b ∈ cell w y) :
      1/2 ≤ (clocks n).real (offer n b (y*w) r) :=
    hc' _ _ (by rw [abs_sub_comm]; exact Failure.cell_dist hb)
  have hp₁ : p/4 ≤ (clocks m).real (offer m (x*w) (y*w) (-amplitude α i)) := by
    rw [div_le_iff₀' (by norm_num)]
    exact hx.trans (attach_level rfl h₁ h₂ (by unfold r; linarith))
  have hp₂ : p/4 ≤ (clocks m).real (offer m 0 (y*w-x*w) (-amplitude α i)) := by
    rw [offer_prob,sub_zero]
    rwa [offer_prob] at hp₁
  have hp₃ : p/4 ≤ (clocks m).real (offer m (y*w-x*w) 0 (-amplitude α i)) := by
    rw [offer_prob,zero_sub,abs_neg]
    rwa [offer_prob,sub_zero] at hp₂
  have ht : m+m = duration (i+(J+1)) := by
    unfold m n duration
    rw [pow_add,pow_succ,← hk]
    ring
  exact (mul_le_mul hp₂ hp₃ (by positivity) measureReal_nonneg).trans
    (join_offers ht (by linarith [amplitude_pos α i]))

end Setup
end Dyad

end
end KPZ.PressureBlocks
