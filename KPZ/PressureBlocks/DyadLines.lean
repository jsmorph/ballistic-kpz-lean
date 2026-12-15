module

public import KPZ.PressureBlocks.DyadSavings
public import KPZ.PressureBlocks.Flow

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real
open scoped Witness

namespace Dyad

variable {α H R p : ℝ} {l : ℤ}

namespace Setup

variable (A : Setup α)

theorem far_offer (i : ℕ) (x y : ℤ) (hR : 0 < R) :
    (clocks (2*duration i:ℕ)).real (offer (2*duration i:ℕ) x y (R*amplitude α i)) *
      |(y:ℝ)-x| ≤ (2+2*A.D+R)*radius α i := by
  let a := amplitude α i
  let W := radius α i
  have ha : 0 < a := amplitude_pos _ _
  have hw : 0 < W := radius_pos _ _
  have hs : 0 < (2:ℝ)^i := by positivity
  let t : ℝ≥0 := (2*duration i:ℕ)
  have ht : 0 < t := by unfold t; rw [Nat.cast_mul,coe_duration]; positivity
  have he : (tiltSpeed (a/W)-speed)*(t:ℝ) ≤ 2*a := by
    have h : tiltSpeed (a/W) ≤ speed+a/2^i := tilt_width ha hs
    have ht' : (t:ℝ) = 2*2^i := by unfold t; simp
    rw [ht']
    apply (mul_le_mul_of_nonneg_right (show tiltSpeed (a/W)-speed ≤ a/2^i by linarith)
      (by positivity : 0 ≤ (2:ℝ)*2^i)).trans
    rw [mul_left_comm,div_mul_cancel₀ _ hs.ne']
  have h := tilt_cost ht (mul_pos hR ha).le x y (a/W)
  rw [← mul_assoc,mul_comm _ (a/W),mul_assoc] at h
  apply le_of_mul_le_mul_left _ (div_pos ha hw)
  change a/W * (_ * _) ≤ a/W*((2+2*A.D+R)*W)
  rw [mul_left_comm _ (2+2*A.D+R),div_mul_cancel₀ _ hw.ne']
  apply h.trans
  have hh : B t 0+beta t*exp 1 ≤ 2*A.D*a := A.double_mean i
  linarith

theorem far_crossing (A : Setup α) (hR : 0 < R) :
    ∀ᶠ i : ℕ in atTop, ∀ (D : Box) (x y : ℤ),
      (law D (duration i)).real (crossing {x} {y} (R*amplitude α i)) * |(y:ℝ)-x| ≤
        4*(2+10*A.D+R)*radius α i := by
  filter_upwards [A.vertical,eventually_ge_atTop 1] with i hv hi D x y
  let n := duration i
  let h := duration (i-1)
  have hh : n = 2*h := by
    unfold n h duration
    rw [← pow_succ',Nat.sub_add_cancel hi]
  have hh' : (2:ℝ)^i/2 ≤ (h:ℝ) := by
    rw [← cast_duration,div_le_iff₀' (by norm_num)]
    exact_mod_cast hh.le
  have hd := A.D_pos
  have h₁ : (law D n).real (crossing {x} {y} (R*amplitude α i)) ≤
      4*(clocks (2*n:ℕ)).real (offer (2*n:ℕ) x y ((8*A.D+R)*amplitude α i)) := by
    apply attach_window (s := 4*A.D*amplitude α i) (h := h) (by omega) D
      _ _ (by linarith)
    · exact fun j hj hj' => hv _ (hh'.trans (Nat.cast_le.mpr hj)) (by change j ≤ 2*n; omega) _
    · exact fun j hj hj' => hv _ (hh'.trans (Nat.cast_le.mpr (by omega)))
        (by change j ≤ 2*n; omega) _
  apply (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show (2+10*A.D+R) = 2+2*A.D+(8*A.D+R) by ring]
  exact A.far_offer i x y (by positivity)

theorem line (A : Setup α) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i : ℕ in atTop, ∀ l : ℤ, L*radius α i ≤ l →
      LineBound (duration i) l (4/amplitude α i) := by
  obtain ⟨M,_,hm⟩ := A.free_bound Nat.one_pos (by norm_num : (0:ℝ) < 8)
  let p := testMass (-4) M
  have hp : 0 < p := testMass_pos _ _
  have hd := A.D_pos
  let L := (4*(2+10*A.D+2)+1)/p
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [hm,A.far_crossing (by norm_num : (0:ℝ) < 2)] with i hm hh l hl D x y hxy
  by_contra! hf
  have ha := amplitude_pos α i
  have hw := radius_pos α i
  have h₂ : -(4/amplitude α i*(2*amplitude α i)) ≤ -4-2 := by
    rw [mul_left_comm,div_mul_cancel₀ _ ha.ne']
    norm_num
  have h₃ := hm _ (one_mul (duration i)).ge D {x} {y} (Or.inl (short_singleton hw.le _))
  rw [show (8:ℝ)/amplitude α i = 2*(4/amplitude α i) by ring] at h₃
  have h₄ := large_free (by positivity) h₂ hf h₃
  have he : L*radius α i ≤ |(y:ℝ)-x| := by
    apply hl.trans
    rw [← Int.cast_sub,← Int.cast_abs]
    apply Int.cast_le.mpr
    rcases hxy with h|h
    · exact (show l ≤ y-x by omega).trans (le_abs_self _)
    · exact (show l ≤ -(y-x) by omega).trans (neg_le_abs _)
  have h₅ : p*(L*radius α i) ≤ 4*(2+10*A.D+2)*radius α i :=
    (mul_le_mul h₄ he (mul_pos hL hw).le measureReal_nonneg).trans (hh D x y)
  unfold L at h₅
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at h₅
  linarith

theorem free_decay (A : Setup α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∀ w : ℤ,
      δ*radius α i ≤ w → (w:ℝ) ≤ radius α i →
      ∀ D : Box, ∀ x y : ℤ, meanFree D (duration i) (4/amplitude α i) (cell w x) (cell w y) ≤
        factor (C-2*c*|(y:ℝ)-x|) := by
  obtain ⟨L,hL,hl⟩ := A.line
  obtain ⟨M,hM,hm⟩ := A.free_bound Nat.one_pos (by norm_num : (0:ℝ) < 4)
  obtain ⟨d,hd⟩ := exists_int_gt (L/δ)
  have hd' : (0:ℝ) < d := (div_pos hL hδ).trans hd
  have hd₀ : 0 < d := by exact_mod_cast hd'
  refine ⟨7+2*M,3*(1/d)/2,by linarith,by positivity,?_⟩
  filter_upwards [hl,hm,(amplitude_large A.alpha).eventually_ge_atTop (4*speed)]
    with i hl hm ha w hw hw'
  have hw₀ : 0 < w := Int.cast_pos (R := ℝ) |>.mp ((mul_pos hδ (radius_pos _ _)).trans_le hw)
  have hl' : L*radius α i ≤ ((d*w:ℤ):ℝ) := by
    rw [Int.cast_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left hw hd'.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hd.le) (radius_pos _ _).le
  have hb : LocalBound (duration i) w (4/amplitude α i) M :=
    fun D _ _ => hm _ (one_mul _).ge D _ _ (Or.inl (short_cell hw' _))
  have ha' := amplitude_pos α i
  have hs : 4/amplitude α i*speed ≤ 1 := by
    rwa [div_mul_eq_mul_div,div_le_iff₀ ha',one_mul]
  intro D x y
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
  exact hb.free_decay_with (zero_le_one.trans hM) hw₀ (by positivity) hs hd₀ (hl _ hl') D x y

theorem cell_decay (A : Setup α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∀ w : ℤ,
      δ*radius α i ≤ w → (w:ℝ) ≤ radius α i →
      Decay (duration i) w (4/amplitude α i) C (2*c) := by
  obtain ⟨C,c,hC,hc,h⟩ := A.free_decay hδ
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [h] with i hi w hw hw' D x y
  exact (meanFixed_le_free _ _ _ _ _).trans (hi w hw hw' D x y)

end Setup
end Dyad

end
end KPZ.PressureBlocks
