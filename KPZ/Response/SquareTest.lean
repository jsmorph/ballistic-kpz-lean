module

public import KPZ.Response.Replacement

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

structure EndpointTest (ℓ : ℕ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∀ x, |f x| ≤ 1
  lipschitz : ∀ x y, √(ℓ:ℝ)*|f x-f y| ≤ |x-y|

/-- The two-interval case of (intrinsic-mix-rate), restricted to endpoint
increments and with the height scale √ℓ from (sq-scale). -/
def EndpointMixing (P : Measure Heights) : Prop :=
  ∃ ν M : ℝ, 0 < ν ∧ 0 < M ∧ ∀ ℓ r : ℕ, 0 < ℓ → 0 < r →
    ∀ a b : ℤ, a+ℓ+(r*ℓ:ℕ) ≤ b → ∀ f : ℝ → ℝ, EndpointTest ℓ f →
      |covariance (f ∘ increment a (a+ℓ)) (f ∘ increment b (b+ℓ)) P| ≤ M*(r:ℝ)^(-ν)

theorem clipped_lipschitz (H x y : ℝ) : |clipped H x - clipped H y| ≤ |x-y| := by
  rw [clipped,clipped,max_comm (-H),max_comm (-H)]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  have h := abs_max_sub_max_le_abs (-x) (-y) (-H)
  have he (z : ℝ) : max (-z) (-H) = -min H z := by
    rcases le_total H z with h'|h'
    · rw [min_eq_left h',max_eq_right (neg_le_neg h')]
    · rw [min_eq_right h',max_eq_left (neg_le_neg h')]
  rw [he,he,neg_sub_neg,neg_sub_neg,abs_sub_comm y,abs_sub_comm (min H y)] at h
  exact h

def truncSquare (H x : ℝ) := clipped H x ^ 2

@[fun_prop] theorem measurable_truncSquare (H : ℝ) : Measurable (truncSquare H) := by
  unfold truncSquare clipped
  fun_prop

variable {H A B : ℝ} {ℓ : ℕ}

theorem square_test (hH : 0 < H) (hℓ : √(ℓ:ℝ) ≤ H) :
    EndpointTest ℓ (fun x => truncSquare H x / (2*H^2)) := by
  refine ⟨by fun_prop,?_,?_⟩
  · intro x
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*H^2),div_le_iff₀ (by positivity),one_mul,
      truncSquare,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_le_sq' (abs_le.mp (clipped_bounds hH.le x)).1
      (abs_le.mp (clipped_bounds hH.le x)).2]
  · intro x y
    rw [← sub_div,truncSquare,truncSquare,sq_sub_sq,abs_div,abs_mul,
      abs_of_pos (by positivity : 0 < 2*H^2),← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h := (abs_add_le (clipped H x) (clipped H y)).trans
      (add_le_add (clipped_bounds hH.le _) (clipped_bounds hH.le _))
    apply (mul_le_mul hℓ (mul_le_mul h (clipped_lipschitz H x y) (by positivity)
      (by positivity)) (by positivity) hH.le).trans_eq
    ring

private theorem square_remainder (hH : 0 < H) (x : ℝ) :
    |x^2 - truncSquare H x| ≤ 1/H^2 * |x|^4 := by
  rcases le_total |x| H with h|h
  · rw [truncSquare,clipped_of_le h,sub_self,abs_zero]
    positivity
  have hs := pow_le_pow_left₀ hH.le h 2
  have hu := pow_le_pow_left₀ (abs_nonneg _) (clipped_abs H x hH.le) 2
  rw [sq_abs,sq_abs] at hu
  rw [truncSquare,abs_of_nonneg (sub_nonneg.mpr hu),one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  exact (mul_le_mul (sub_le_self _ (sq_nonneg _)) hs (sq_nonneg _) (sq_nonneg _)).trans_eq
    (by rw [show |x|^4 = |x|^2 * |x|^2 by ring,sq_abs])

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ}

theorem NormBound.trunc_square (h : NormBound P X 8 A) (hH : 0 < H) :
    NormBound P (truncSquare H ∘ X) 2 (A^2) ∧
    NormBound P (X^2 - truncSquare H ∘ X) 2 (1/H^2 * A^4) := by
  have h₂ := (h.down (by norm_num : (4:ENNReal) ≤ 8)).sq
  have hm := ((measurable_truncSquare H).comp_aemeasurable h.finite.aemeasurable).aestronglyMeasurable
  constructor
  · apply h₂.mono_ae hm
    filter_upwards with x
    simp only [Function.comp_apply,truncSquare,Pi.pow_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (clipped_abs _ _ hH.le) _
  have h₄ : NormBound P (fun x => |X x|^4) 2 (A^4) := by
    have he := NormBound.abs_rpow (μ := P) (X := X) (A := A) (p := 2) (q := 4)
      (by norm_num; exact h) (by norm_num)
    norm_num at he
    exact he
  apply (h₄.const_mul (by positivity : 0 ≤ 1/H^2)).mono_ae
    (h₂.finite.aestronglyMeasurable.sub hm)
  exact ae_of_all _ fun x => (square_remainder hH (X x)).trans (le_abs_self _)

theorem square_covariance (hX : NormBound P X 8 A) (hY : NormBound P Y 8 A)
    (hH : 0 < H)
    (hm : |covariance (fun x => truncSquare H (X x)/(2*H^2))
      (fun x => truncSquare H (Y x)/(2*H^2)) P| ≤ B) :
    |covariance (X^2) (Y^2) P| ≤ 4*A^6/H^2 + 4*H^4*B := by
  let U := truncSquare H ∘ X
  let Z := truncSquare H ∘ Y
  have hX' := (hX.down (by norm_num : (4:ENNReal) ≤ 8)).sq
  have hY' := (hY.down (by norm_num : (4:ENNReal) ≤ 8)).sq
  obtain ⟨hU,he⟩ := hX.trunc_square hH
  obtain ⟨hZ,hf⟩ := hY.trunc_square hH
  have h₁ := he.covariance hY'
  have h₂ := hU.covariance hf
  rw [covariance_sub_left hX'.finite hU.finite hY'.finite] at h₁
  rw [covariance_sub_right hU.finite hY'.finite hZ.finite] at h₂
  rw [covariance_fun_div_left,covariance_fun_div_right,abs_div,abs_div,
    abs_of_pos (by positivity : 0 < 2*H^2),
    div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at hm
  have he' := (abs_sub_le (covariance (X^2) (Y^2) P) (covariance U (Y^2) P)
    (covariance U Z P)).trans (add_le_add h₁ h₂)
  have add_sub (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_add_le (a-b) b
  exact ((add_sub _ _).trans (add_le_add he' hm)).trans_eq (by ring)

end Response

end
end KPZ
