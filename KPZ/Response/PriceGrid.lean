module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

def offer (x y z : ℝ) := max 0 (max x (max y z))

def clipped (H x : ℝ) := max (-H) (min H x)

def residual (H x : ℝ) := H - clipped H x

theorem clipped_bounds {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |clipped H x| ≤ H :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clipped_of_le {H x : ℝ} (hx : |x| ≤ H) : clipped H x = x := by
  rw [clipped,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

theorem clipped_abs (H x : ℝ) (hH : 0 ≤ H) : |clipped H x| ≤ |x| := by
  rcases le_total |x| H with h|h
  · exact (congrArg abs (clipped_of_le h)).le
  exact (clipped_bounds hH x).trans h

theorem residual_bounds {H : ℝ} (hH : 0 ≤ H) (x : ℝ) :
    0 ≤ residual H x ∧ residual H x ≤ 2*H := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (clipped_bounds hH x)
  unfold residual
  constructor <;> linarith

theorem residual_shift {H h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    residual H (x-h) ≤ residual H x + h := by
  have hl : min H x ≤ min H (x-h) + h := by
    rw [← min_add_add_right]
    exact le_min (by linarith [min_le_left H x]) (by linarith [min_le_right H x])
  have hc : clipped H x ≤ clipped H (x-h) + h := by
    unfold clipped
    exact max_le (by linarith [le_max_left (-H) (min H (x-h))])
      (by linarith [le_max_right (-H) (min H (x-h))])
  unfold residual
  linarith

def gridSum (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, f i j k

theorem gridSum_mono {n : ℕ} {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i j k, f i j k ≤ g i j k) : gridSum n f ≤ gridSum n g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h i j k

theorem gridSum_mul (n : ℕ) (a : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    gridSum n (fun i j k => a * f i j k) = a * gridSum n f := by
  simp only [gridSum,Finset.mul_sum]

theorem gridSum_product (n : ℕ) (f g l : ℕ → ℝ) :
    gridSum n (fun i j k => f i * g j * l k) =
      (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range n, g j) * (∑ k ∈ Finset.range n, l k) := by
  simp only [gridSum,← Finset.mul_sum,← Finset.sum_mul]

def price (H h : ℝ) (i : ℕ) := (i : ℝ)*h - H

theorem price_succ (H h : ℝ) (i : ℕ) : price H h (i+1) = price H h i + h := by
  unfold price
  push_cast
  ring

private def step (h x : ℝ) := h + (max 0 (x-h) - max 0 x)

private theorem step_bounds {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : 0 ≤ step h x ∧ step h x ≤ h := by
  unfold step
  constructor
  · have hp : max 0 x ≤ h + max 0 (x-h) :=
      max_le (by linarith [le_max_left 0 (x-h)]) (by linarith [le_max_right 0 (x-h)])
    linarith
  · linarith [max_le_max (le_refl 0) (sub_le_self x hh)]

def diagonal (h x y z : ℝ) := h + (offer (x-h) (y-h) (z-h) - offer x y z)

private theorem diagonal_step (h x y z : ℝ) : diagonal h x y z = step h (max x (max y z)) := by
  simp only [diagonal,offer,step,max_sub_sub_right]

private theorem diagonal_lower {h : ℝ} (hh : 0 ≤ h) (x y z : ℝ) :
    step h x * step h y * step h z ≤ h^2 * diagonal h x y z := by
  have hx := step_bounds hh x
  have hy := step_bounds hh y
  have hz := step_bounds hh z
  rw [diagonal_step,sq]
  rcases max_choice x (max y z) with he|he
  · rw [he,mul_comm _ (step h x),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hx.1) hz.1 |>.trans
      (mul_le_mul_of_nonneg_left hz.2 (mul_nonneg hx.1 hh))
  rw [he]
  rcases max_choice y z with he'|he'
  · rw [he',mul_right_comm h]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx.2 hy.1) hz.1).trans
      (mul_le_mul_of_nonneg_left hz.2 (mul_nonneg hh hy.1))
  · rw [he']
    exact mul_le_mul_of_nonneg_right (mul_le_mul hx.2 hy.2 hy.1 hh) hz.1

private theorem step_eq_zero {h x : ℝ} (hh : 0 ≤ h) (hx : h ≤ x) : step h x = 0 := by
  rw [step,max_eq_right (sub_nonneg.mpr hx),max_eq_right (hh.trans hx)]
  ring

private theorem step_eq_full {h x : ℝ} (hh : 0 ≤ h) (hx : x ≤ h) : step h (x-h) = h := by
  rw [step,max_eq_left (by linarith : x-h-h ≤ 0),max_eq_left (sub_nonpos.mpr hx)]
  ring

private theorem diagonal_upper {h : ℝ} (hh : 0 ≤ h) (x y z : ℝ) :
    h^2 * diagonal h x y z ≤ step h (x-h) * step h (y-h) * step h (z-h) := by
  rw [diagonal_step]
  rcases le_total (max x (max y z)) h with he|he
  · obtain ⟨hx,hyz⟩ := max_le_iff.mp he
    obtain ⟨hy,hz⟩ := max_le_iff.mp hyz
    rw [step_eq_full hh hx,step_eq_full hh hy,step_eq_full hh hz,← sq]
    exact mul_le_mul_of_nonneg_left (step_bounds hh _).2 (sq_nonneg _)
  rw [step_eq_zero hh he,mul_zero]
  exact mul_nonneg (mul_nonneg (step_bounds hh _).1 (step_bounds hh _).1) (step_bounds hh _).1

private theorem residual_formula {H : ℝ} (hH : 0 ≤ H) (x : ℝ) :
    residual H x = 2*H + (max 0 (x-H) - max 0 (x+H)) := by
  unfold residual clipped
  rcases le_total x (-H) with h|h
  · rw [min_eq_right (by linarith : x ≤ H),max_eq_left h,
      max_eq_left (by linarith : x-H ≤ 0),max_eq_left (by linarith : x+H ≤ 0)]
    ring
  rw [max_eq_right (by linarith : 0 ≤ x+H)]
  rcases le_total x H with hu|hu
  · rw [min_eq_right hu,max_eq_right h,max_eq_left (sub_nonpos.mpr hu)]
    ring
  rw [min_eq_left hu,max_eq_right (by linarith : -H ≤ H),max_eq_right (sub_nonneg.mpr hu)]
  ring

private theorem sum_step {H h : ℝ} (hH : 0 ≤ H) {n : ℕ} (hn : (n : ℝ)*h = 2*H) (x : ℝ) :
    ∑ i ∈ Finset.range n, step h (x - price H h i) = residual H x := by
  let F (i : ℕ) := max 0 (x - price H h i)
  have he (i) : step h (x - price H h i) = h + (F (i+1) - F i) := by
    simp only [step,F,price_succ,sub_add_eq_sub_sub]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.sum_range_sub,hn]
  simp [F,price,hn,residual_formula hH,show 2*H-H=H by ring]

def priceApprox (n : ℕ) (H h x y z : ℝ) :=
  h^2 * gridSum n (fun i j k =>
    diagonal h (x - price H h i) (y - price H h j) (z - price H h k))

theorem priceApprox_lower {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h) {n : ℕ}
    (hn : (n : ℝ)*h = 2*H) (x y z : ℝ) :
    residual H x * residual H y * residual H z ≤ priceApprox n H h x y z := by
  rw [← sum_step hH hn,← sum_step hH hn,← sum_step hH hn,← gridSum_product,
    priceApprox,← gridSum_mul]
  exact gridSum_mono fun _ _ _ => diagonal_lower hh _ _ _

private theorem residual_error {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h) (x y z : ℝ) :
    (residual H (x-h) - residual H x) * residual H y * residual H z ≤ h*(2*H)^2 := by
  have hx := sub_le_iff_le_add'.mpr (residual_shift (H := H) hh x)
  obtain ⟨hy₀,hy⟩ := residual_bounds hH y
  obtain ⟨hz₀,hz⟩ := residual_bounds hH z
  rw [mul_assoc,sq]
  exact mul_le_mul hx (mul_le_mul hy hz hz₀ (by positivity)) (mul_nonneg hy₀ hz₀) hh

theorem priceApprox_upper {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h) {n : ℕ}
    (hn : (n : ℝ)*h = 2*H) (x y z : ℝ) :
    priceApprox n H h x y z ≤ residual H x * residual H y * residual H z + 3*h*(2*H)^2 := by
  apply le_trans (b := residual H (x-h) * residual H (y-h) * residual H (z-h))
  · rw [← sum_step hH hn,← sum_step hH hn,← sum_step hH hn,← gridSum_product,
      priceApprox,← gridSum_mul]
    apply gridSum_mono
    intro i j k
    rw [sub_right_comm x h,sub_right_comm y h,sub_right_comm z h]
    exact diagonal_upper hh _ _ _
  linarith [residual_error hH hh x (y-h) (z-h),residual_error hH hh y x (z-h),
    residual_error hH hh z x y]

end Response

end
end KPZ
