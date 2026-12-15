module

public import KPZ.Mixing.Phase
public import KPZ.Mixing.Law

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles ProbabilityTheory

variable {σ : LineLaw} {a b c d : ℝ}

private theorem linear {f : ℝ → ℝ} (hz : f 0 = 0) (h : ∀ x, 0 ≤ f x)
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y)
    (x : ℝ) (hx : 0 ≤ x) : f x = f 1*x := by
  have hm (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : f u ≤ f v := by
    have ht := ha _ _ hu (sub_nonneg.mpr huv)
    rw [add_sub_cancel] at ht
    exact ht.symm ▸ le_add_of_nonneg_right (h _)
  have he (n : ℕ) (z : ℝ) (hz' : 0 ≤ z) : f (n*z) = n*f z := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_add_one,add_mul,one_mul,ha _ _ (by positivity) hz',ih,add_mul,one_mul]
  have hn (n : ℕ) : f n = n*f 1 := by simpa using he n 1 zero_le_one
  by_contra hne
  obtain ⟨n,h₁⟩ := exists_nat_gt (f 1 / |f x - f 1*x|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))] at h₁
  let m := ⌊n*x⌋₊
  have hf : (m:ℝ) ≤ n*x := Nat.floor_le (by positivity)
  have hf' : (n:ℝ)*x < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ := hm _ _ (Nat.cast_nonneg _) hf
  have h₃ := hm _ _ (by positivity) hf'.le
  rw [hn,he _ _ hx] at h₂
  rw [he _ _ hx,ha _ _ (Nat.cast_nonneg _) zero_le_one,hn] at h₃
  apply h₁.not_ge
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul,abs_le]
  constructor <;> linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hf (h 1),
    mul_le_mul_of_nonneg_right hf'.le (h 1)]

theorem MeanTest.orthogonal (ht : MeanTest σ) (h : RegularLaw σ)
    (hab : a ≤ c) (hbc : b ≤ c) (hcd : c < d) :
    (∫ f, gap a b f * gap c d f ∂(σ : Measure Line)) = 0 := by
  apply Mixing.orthogonal (measurable_gap _ _)
    ((h.mem_gap _ _).mono_exponent (by norm_num))
    ((h.mem_gap _ _).mono_exponent (by norm_num)) (h.mean_gap _ _)
  intro t
  simpa [phase,gap] using ht c d hcd (fun _ : Unit => a) (fun _ => b) (fun _ => t)
    (fun _ => ⟨hab,hbc⟩)

theorem MeanTest.second_add (ht : MeanTest σ) (h : RegularLaw σ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : second σ (a+b) = second σ a + second σ b := by
  rcases hb.eq_or_lt with rfl|hb
  · simp [h.second_zero]
  have he := ht.orthogonal h ha le_rfl (show a < a+b by linarith)
  let X := gap 0 a
  let Y := gap a (a+b)
  have hx : Integrable (fun f => X f^2) (σ : Measure Line) := h.gap_sq _ _
  have hy : Integrable (fun f => Y f^2) (σ : Measure Line) := h.gap_sq _ _
  have hz : Integrable (fun f => 2*(X f*Y f)) (σ : Measure Line) :=
    (((h.mem_gap _ _).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 8)).integrable_mul
      ((h.mem_gap _ _).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 8))).const_mul _
  have hw (f : Line) : gap 0 (a+b) f^2 = X f^2 + (Y f^2 + 2*(X f*Y f)) := by
    simp only [X,Y,gap]
    ring
  have hr := h.gap_second 0 (a+b)
  rw [sub_zero] at hr
  rw [← hr]
  simp_rw [hw]
  have hu : Integrable (fun f => Y f^2 + 2*(X f*Y f)) (σ : Measure Line) := hy.add hz
  rw [integral_add hx hu,
    integral_add hy hz,integral_const_mul]
  unfold X Y
  rw [he,mul_zero,add_zero,h.gap_second,h.gap_second,sub_zero,add_sub_cancel_left]

theorem MeanTest.second (ht : MeanTest σ) (h : RegularLaw σ) (x : ℝ) :
    Mixing.second σ x = Mixing.second σ 1 * |x| := by
  have hn (y : ℝ) : 0 ≤ Mixing.second σ y := integral_nonneg (fun _ => sq_nonneg _)
  have hl := linear h.second_zero hn (fun _ _ => ht.second_add h) |x| (abs_nonneg _)
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at hl ⊢
    exact hl
  rw [abs_of_nonpos hx,h.second_neg] at hl
  rwa [abs_of_nonpos hx]


theorem MeanTest.size_le (ht : MeanTest σ) (h : RegularLaw σ) (ha : 0 ≤ a) :
    size σ a ≤ Real.sqrt (Mixing.second σ 1) * Real.sqrt a := by
  have hh := h.size_sq a
  rw [ht.second h,abs_of_nonneg ha] at hh
  rw [← Real.sqrt_mul (h.second_pos (by norm_num : (0:ℝ)<1)).le]
  exact Real.le_sqrt_of_sq_le hh

theorem MeanTest.normalized (ht : MeanTest σ) (h : RegularLaw σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a ≤ b →
      Response.NormBound (σ : Measure Line) (gap a b) 8 (C*Real.sqrt (b-a)) := by
  obtain ⟨B,hB,hb⟩ := h.moments
  have hD := h.second_pos (by norm_num : (0:ℝ)<1)
  refine ⟨B*Real.sqrt (Mixing.second σ 1),by positivity,fun a b hab => ?_⟩
  rcases hab.eq_or_lt with rfl|hab
  · rw [sub_self,Real.sqrt_zero,mul_zero,show gap a a = 0 by ext; simp [gap]]
    exact ⟨MemLp.zero,by rw [lpNorm_zero]⟩
  rw [mul_assoc]
  exact (hb _ _ hab).mono (mul_le_mul_of_nonneg_left
    (ht.size_le h (sub_nonneg.mpr hab.le)) hB.le)

theorem MeanTest.square_gap (ht : MeanTest σ) (h : RegularLaw σ) (a b : ℝ) :
    (∫ f, gap a b f ^ 2 ∂(σ : Measure Line)) = Mixing.second σ 1 * |b-a| :=
  (h.gap_second a b).trans (ht.second h _)

theorem MeanTest.cov (ht : MeanTest σ) (h : RegularLaw σ) (x y : ℝ) :
    covariance (fun f => f x) (fun f => f y) (σ : Measure Line) =
      Mixing.second σ 1 / 2 * (|x| + |y| - |x-y|) := by
  have hm (x) := (h.mem x).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 8)
  have hv (x) : variance (fun f => f x) (σ : Measure Line) = Mixing.second σ 1 * |x| := by
    rw [variance_eq_sub (hm x),h.mean,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    exact ht.second h _
  have hg : variance (gap y x) (σ : Measure Line) = Mixing.second σ 1 * |x-y| := by
    rw [variance_eq_sub ((h.mem_gap y x).mono_exponent (by norm_num)),
      h.mean_gap,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    exact ht.square_gap h _ _
  have he := variance_sub (hm x) (hm y)
  change variance (gap y x) (σ : Measure Line) = _ at he
  rw [hg,hv,hv] at he
  linarith

end
end KPZ.Mixing
