module

public import KPZ.Comparison.Exponential

@[expose] public section

namespace KPZ.Comparison

open Real Penalty
noncomputable section

variable {s w u v p : ℝ} {z : Point} {S : Finset Point}

def tilt (s w u v : ℝ) (z i : Point) :=
  exp (-((1+s^2)*span z i - (u*(i.1-z.1)+v*(i.2-z.2)))/w)

theorem tilt_stripe (hw : 1 ≤ w)
    {m : ℝ} (h : ∀ x y : ℝ, s^2/2*|x| + s/2*|y-m*x| ≤
      (1+s^2)*radius x y - (u*x+v*y)) (z i : Point) :
    tilt s w u v z i ≤ stripe (s^2/(2*w)) (s/(2*w)) m z i := by
  have hw₀ : 0 < w := by linarith
  rw [tilt,stripe,exp_le_exp,span]
  specialize h (i.1-z.1) (i.2-z.2)
  apply (div_le_div_of_nonneg_right (neg_le_neg h) hw₀.le).trans
  exact le_of_eq (by ring)

theorem tilt_axis (hw : 1 ≤ w) (hs : 0 < s) (hs' : s ≤ 1)
    {m : ℝ} (h : ∀ x y : ℝ, s^2/2*|x| + s/2*|y-m*x| ≤
      (1+s^2)*radius x y - (u*x+v*y)) (z : Point) (S : Finset Point) :
    ∑ i ∈ S, tilt s w u v z i ≤ 108*w^2/s^3 := by
  have hw₀ : 0 < w := by linarith
  have ha : s^2/(2*w) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hb : s/(2*w) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  apply (Finset.sum_le_sum (fun i _ => tilt_stripe hw h z i)).trans
  apply (stripe_sum (by positivity) ha (by positivity) hb m z S).trans
  field_simp
  norm_num

theorem tilt_swap (s w u v : ℝ) (z i : Point) :
    tilt s w v u z.swap i.swap = tilt s w u v z i := by
  simp only [tilt,span,radius,Prod.fst_swap,Prod.snd_swap]
  rw [add_comm (_^2) (_^2),add_comm (v*_) (u*_)]

theorem tilt_sum (hw : 1 ≤ w) (hs : 0 < s) (hs' : s ≤ 1)
    (h : u^2+v^2 = 1 ∨ (u = 0 ∧ v = 0)) (z : Point) (S : Finset Point) :
    ∑ i ∈ S, tilt s w u v z i ≤ 108*w^2/s^3 := by
  rcases h with h|⟨rfl,rfl⟩
  · rcases le_or_gt (1/2) |u| with hu|hu
    · exact tilt_axis hw hs hs' (projection_cost h hu hs.le) z S
    have hv : 1/2 ≤ |v| := by
      nlinarith [sq_abs v,sq_abs u,abs_nonneg v,abs_nonneg u]
    rw [add_comm] at h
    have he := tilt_axis hw hs hs' (projection_cost h hv hs.le) z.swap (S.image Prod.swap)
    rw [Finset.sum_image (fun i _ j _ h => Prod.swap_injective h)] at he
    simpa only [tilt_swap] using he
  apply tilt_axis hw hs hs' (m := 0) _ z S
  intro x y
  have hh : |y| ≤ radius x y := by
    simpa only [radius,add_comm (y^2) (x^2)] using abs_le_radius y x
  simp only [zero_mul,sub_zero,add_zero]
  linarith [mul_le_mul_of_nonneg_left (abs_le_radius x y) (sq_nonneg s),
    mul_le_mul_of_nonneg_right hs' (abs_nonneg y),radius_nonneg x y,
    mul_nonneg (sq_nonneg s) (radius_nonneg x y)]

theorem tilt_mass (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : s^3 = 8192*p*w^2) (h : u^2+v^2 = 1 ∨ (u = 0 ∧ v = 0))
    (z : Point) (S : Finset Point) :
    2*(p*exp 2) * ∑ i ∈ S, tilt s w u v z i ≤ 1 := by
  have hw₀ : 0 < w := by linarith
  have he : p = s^3/(8192*w^2) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [he]
  rcases hs.eq_or_lt with h₀|h₀
  · simp [← h₀]
  apply (mul_le_mul_of_nonneg_left (tilt_sum hw h₀ hs' h z S) (by positivity)).trans
  have he' : exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_three,exp_pos 1]
  field_simp
  linarith

end
end KPZ.Comparison
