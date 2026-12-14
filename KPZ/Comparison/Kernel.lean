module

public import KPZ.Comparison.Transverse

@[expose] public section

namespace KPZ.Comparison

open Real Penalty
noncomputable section

def kernel (w a : ℝ) (z y : Point) := exp (-(a * span z y)/w)

variable {s w a u v p : ℝ} {z x : Point}

theorem kernel_pos (w a : ℝ) (z y : Point) : 0 < kernel w a z y := exp_pos _

theorem kernel_sq (w a : ℝ) (z y : Point) :
    kernel w a z y = kernel (2*w) a z y ^ 2 := by
  rw [kernel,kernel,sq,← exp_add]
  congr 1
  ring

theorem kernel_le (hw : 1 ≤ w) (a s : ℝ) (z y : Point) :
    kernel w (a+s^2) z y ≤ kernel w a z y := by
  simp only [kernel,exp_le_exp]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hr : 0 ≤ span z y := radius_nonneg _ _
  gcongr
  exact le_add_of_nonneg_right (sq_nonneg _)

def projection (u v : ℝ) (z y : Point) :=
  u*((y.1:ℝ)-z.1) + v*((y.2:ℝ)-z.2)

theorem via (h : u^2+v^2 = 1) (he : span z x = projection u v z x)
    (ha : 1 ≤ a) (hw : 1 ≤ w) (s : ℝ) (y : Point) :
    kernel w (a+s^2) z y * kernel w a y x ≤ tilt s w u v z y * kernel w a z x := by
  have hp (i j : Point) : projection u v i j ≤ span i j := projection_le h _ _
  have hl : span z x = projection u v z y + projection u v y x := by
    rw [he]
    unfold projection
    ring
  have ht : 0 ≤ span z y + span y x - span z x := by linarith [hp z y,hp y x]
  unfold kernel tilt
  rw [← exp_add,← exp_add,exp_le_exp,← add_div,← add_div]
  change _ ≤ (-((1+s^2)*span z y - projection u v z y) + -(a*span z x))/w
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith [hp y x,mul_nonneg (sub_nonneg.mpr ha) ht]

theorem kernel_mass (ha : 1 ≤ a) (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : s^3 = 8192*p*w^2) (hn : 0 ≤ p) (z : Point) (S : Finset Point) :
    2*(p*exp 2) * ∑ i ∈ S, kernel w (a+s^2) z i ≤ 1 := by
  apply le_trans _ (tilt_mass hw hs hs' hp (.inr ⟨rfl,rfl⟩) z S)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [kernel,tilt,exp_le_exp,zero_mul,add_zero,sub_zero]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hr : 0 ≤ span z i := radius_nonneg _ _
  gcongr

theorem kernel_convolution (ha : 1 ≤ a) (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : s^3 = 8192*p*w^2) (hn : 0 ≤ p) (z x : Point) (S : Finset Point) :
    2*(p*exp 2) * ∑ i ∈ S, kernel w (a+s^2) z i * kernel w a i x ≤ kernel w a z x := by
  obtain ⟨u,v,h,he⟩ := direction ((x.1:ℝ)-z.1) ((x.2:ℝ)-z.2)
  have ht := tilt_mass hw hs hs' hp (.inl h) z S
  have hv := via (z := z) (x := x) h he ha hw s
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hv i)) (by positivity)).trans
  rw [← Finset.sum_mul,← mul_assoc]
  exact mul_le_of_le_one_left (kernel_pos _ _ _ _).le ht

end
end KPZ.Comparison
