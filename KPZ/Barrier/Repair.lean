module

public import KPZ.Barrier.Iteration
public import KPZ.Fields.Modulus

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields

variable {n i j k l : ℕ} {ω : Sample n} {Z : Zone}
  {P Q : Track} {a b r ε : ℝ}

def charge (P : Track) (i j : ℕ) := P.cost j - P.cost i

def SavingsBound (P : Track) (i j : ℕ) (ε : ℝ) :=
  ∀ k l, i ≤ k → k ≤ l → l ≤ j → -ε ≤ charge P k l

theorem SavingsBound.low (h : SavingsBound P i j ε) : Low P i j (charge P i j + 2*ε) := by
  intro k l hik hkl hlj
  have h₁ := h i k le_rfl hik (hkl.trans hlj)
  have h₂ := h l j (hik.trans hkl) hlj le_rfl
  unfold charge at *
  linarith

theorem Low.replace (h : Low P 0 j a) (hk : k ≤ j)
    (hn : SavingsBound Q k j ε) (hc : charge Q k j ≤ charge P k j + b)
    (he : 0 ≤ ε) (hb : 0 ≤ b) :
    Low (Barrier.glue P Q k) 0 j (a+b+2*ε) := by
  intro u v hu hv hj
  rcases le_total v k with h'|h'
  · rw [cost_left _ _ h',cost_left _ _ (hv.trans h')]
    linarith only [h u v hu hv hj,he,hb]
  rw [cost_right _ _ h']
  rcases le_total k u with h₁|h₁
  · rw [cost_right _ _ h₁,add_sub_add_right_eq_sub]
    have h₂ := hn.low u v h₁ hv hj
    unfold charge at *
    linarith only [hc,h₂,h k j (by omega) hk le_rfl]
  rw [cost_left _ _ h₁]
  have h₂ := hn v j h' hj le_rfl
  unfold charge at *
  linarith only [he,hc,h₂,h u j hu (hv.trans hj) le_rfl]

theorem Walk.charge_upper (h : Walk Z ω i j P) (hij : i ≤ j) :
    charge P i j ≤ speed*((j:ℝ)-i) := by
  induction j,hij using Nat.le_induction with
  | base => simp [charge]
  | succ j hij ih =>
    obtain ⟨_,_,m,_,hc⟩ := h.2 j hij (by omega)
    specialize ih (h.sub le_rfl (Nat.le_succ _))
    unfold charge at *
    rw [Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) m]

theorem Walk.low (h : Walk Z ω i j P) : Low P i j (speed*((j:ℝ)-i)) := by
  intro k l hik hkl hlj
  exact ((h.sub hik hlj).charge_upper hkl).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (by exact_mod_cast hlj) (by exact_mod_cast hik)) speed_pos.le)

theorem loss_change {x y : ℝ} (hx : |x| ≤ 3/4) (hy : |y| ≤ 3/4) :
    loss y ≤ loss x + 4*speed*|y-x| := by
  rw [← loss_abs x,← loss_abs y]
  have hy' : |y| ≤ 1 := by linarith
  have hs := speed_pos
  rcases le_or_gt |y| |x| with h|h
  · exact (loss_mono ⟨abs_nonneg _,hy'⟩ ⟨abs_nonneg _,by linarith⟩ h).trans
      (le_add_of_nonneg_right (by positivity))
  have hh := loss_convex.secant_mono_aux1
    (show |x| ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith [abs_nonneg x],by linarith⟩)
    (show (1:ℝ) ∈ Set.Icc (-1:ℝ) 1 by norm_num) h (by linarith)
  have h₀ := loss_nonneg (show |x| ≤ 1 by linarith)
  rw [← loss_abs x] at h₀
  have he := loss_mono (show |x| ∈ Set.Icc (0:ℝ) 1 from ⟨abs_nonneg _,by linarith⟩)
    ⟨abs_nonneg _,hy'⟩ h.le
  have hm := loss_upper (by norm_num : |(1:ℝ)| ≤ 1)
  linarith only [hh,mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr he),
    mul_nonneg (sub_nonneg.mpr h.le) h₀,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub y x) hs.le]

theorem shape_change {t : ℝ≥0} (ht : 0 < t) {x y z : ℤ} (hy : |(y:ℝ)-x| ≤ t/2)
    (hz : |(z:ℝ)-x| ≤ t/2) :
    shapeCost t x z ≤ shapeCost t x y + 4*speed*|(z:ℝ)-y| := by
  have ht₀ := NNReal.coe_pos.mpr ht
  have hh (u : ℝ) (h : |u| ≤ t/2) : |u/t| ≤ 3/4 := by
    rw [abs_div,abs_of_pos ht₀,div_le_iff₀ ht₀]
    linarith
  have hl := mul_le_mul_of_nonneg_left (loss_change (hh _ hy) (hh _ hz)) ht₀.le
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ht₀,mul_add,
    mul_left_comm (t:ℝ),mul_div_cancel₀ _ ht₀.ne'] at hl
  exact hl

end
end KPZ.Barrier
