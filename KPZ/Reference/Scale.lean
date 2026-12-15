module

public import KPZ.Reference.Output

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

variable {p h y : ℝ} {n : ℕ}

def rate (p : ℝ) (n : ℕ) : Rate :=
  if ht : (1/2+p/(4*n) : ℝ) ∈ Set.Ioo 0 1 then ⟨_,ht⟩
  else ⟨1/2,by constructor <;> norm_num⟩

def correction (p : ℝ) (n : ℕ) : ℝ := 1 - (p/(2*n))^2

def half (h : ℝ) (n : ℕ) := ⌊(h/2)*(n:ℝ)^3⌋₊

def site (y : ℝ) (n : ℕ) : ℤ := ⌊y*(n:ℝ)^2⌋

def scaledOutput (h y : ℝ) (n : ℕ) (w : State) :=
  height (2*half h n) w (half h n + site y n) / (2*n)

def predicted (p h y : ℝ) (n : ℕ) :=
  (p*((site y n:ℝ)/n^2) + p^2/2*((half h n:ℝ)/n^3))/correction p n

theorem rate_eq (p : ℝ) :
    ∀ᶠ n in atTop, (rate p n).val = 1/2+p/(4*n) := by
  have ht : Tendsto (fun n : ℕ => (1/2+p/(4*n):ℝ)) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1/2:ℝ))).add
      ((tendsto_const_nhds (x := p)).div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4)))
  filter_upwards [ht.eventually (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) < 1))] with n hn
  change (1/2+p/(4*n) : ℝ) ∈ Set.Ioo 0 1 at hn
  rw [rate,dite_eq_left hn]

theorem correction_tendsto (p : ℝ) :
    Tendsto (correction p) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := p)).div_atTop
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  unfold correction
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (ht.pow 2)

theorem rate_id (hn : 0 < n) (hr : (rate p n).val = 1/2+p/(4*n)) :
    4*(rate p n).val*(1-(rate p n).val) = correction p n ∧
    2*(n:ℝ)*(2*(rate p n).val-1) = p := by
  rw [hr,correction]
  constructor <;> field_simp <;> ring

theorem scaled_mean (h y : ℝ) (hn : 0 < n) (hr : (rate p n).val = 1/2+p/(4*n)) :
    HasMean (process (rate p n)) (scaledOutput h y n) (predicted p h y n) := by
  let a := (rate p n).val
  have ha : 0 < a := (rate p n).property.1
  have hb : 0 < 1-a := sub_pos.mpr (rate p n).property.2
  obtain ⟨hc,hp⟩ := rate_id hn hr
  apply ((output_mean (rate p n) (2*half h n) (half h n + site y n)).mul
    ((2*(n:ℝ))⁻¹)).congr
  · intro w
    rw [scaledOutput,div_eq_inv_mul]
  · unfold predicted slope
    rw [← hc]
    push_cast
    dsimp only [a] at ha hb
    generalize (rate p n).val = q at ha hb hp ⊢
    rw [← hp]
    field_simp
    ring

theorem half_limit (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ => (half h n:ℝ)/n^3) atTop (𝓝 (h/2)) :=
  (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ h/2)).comp
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)

theorem site_limit (y : ℝ) :
    Tendsto (fun n : ℕ => (site y n:ℝ)/n^2) atTop (𝓝 y) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := y)).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually_gt_atTop 0] with n hn
    rw [sub_div' hn.ne',div_le_div_iff_of_pos_right hn]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [ht.eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ hn).mpr (Int.floor_le _)

theorem predicted_limit (p y : ℝ) (hh : 0 ≤ h) :
    Tendsto (predicted p h y) atTop (𝓝 (p*y + h*p^2/4)) := by
  have ht := (((site_limit y).const_mul p).add ((half_limit hh).const_mul (p^2/2))).div
    (correction_tendsto p) one_ne_zero
  rw [show (p*y + p^2/2*(h/2))/1 = p*y + h*p^2/4 by ring] at ht
  exact ht

theorem mean_current (p y : ℝ) (hh : 0 ≤ h) :
    Tendsto (fun n => ∫ w, scaledOutput h y n w ∂process (rate p n))
      atTop (𝓝 (p*y + h*p^2/4)) := by
  apply (predicted_limit p y hh).congr'
  filter_upwards [eventually_gt_atTop 0,rate_eq p] with n hn hr
  exact (scaled_mean h y hn hr).2.symm

end
end KPZ.Reference
