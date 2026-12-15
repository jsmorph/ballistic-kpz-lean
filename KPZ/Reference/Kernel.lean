module

public import KPZ.Reference.InputBound
public import KPZ.Reference.Point

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Set Profiles
open Response (walk)

variable {p h y u : ℝ} {n : ℕ} {i : ℤ}

def starts (h y : ℝ) (n : ℕ) : Set ℤ :=
  Icc (site y n - half h n) (site y n + half h n)

theorem starts_eq (h y : ℝ) (n : ℕ) :
    starts h y n = Icc ((half h n + site y n:ℤ) - (↑(2*half h n:ℕ):ℤ))
      (half h n + site y n) := by
  unfold starts
  congr 1 <;> push_cast <;> ring

theorem reachable (hh : 0 < h) (y u : ℝ) :
    ∀ᶠ n in atTop, site u n ∈ starts h y n := by
  have ht : Tendsto (fun n : ℕ => (half h n:ℝ)/n^2) atTop atTop := by
    have hs := (half_limit hh.le).pos_mul_atTop (by positivity)
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply hs.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have hm := (site_limit u).sub (site_limit y)
  filter_upwards [hm.abs.eventually_lt_const (lt_add_one |u-y|),
      ht.eventually_gt_atTop (|u-y|+1),eventually_gt_atTop 0] with n h₁ h₂ hn
  have hl := h₁.trans h₂
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    div_lt_div_iff_of_pos_right (by positivity)] at hl
  have he : |site u n - site y n| < (half h n:ℤ) := by exact_mod_cast hl
  rw [starts,mem_Icc]
  rw [abs_lt] at he
  omega

def kernel (h y : ℝ) (n : ℕ) (z : Environment) (i : ℤ) :=
  point z i (2*half h n) (half h n + site y n) / (2*n)

@[fun_prop] theorem continuous_kernel (h y : ℝ) (n : ℕ) (i : ℤ) :
    Continuous (fun z => kernel h y n z i) :=
  (continuous_point _ _ _).div_const _

theorem integrable_kernel (h y : ℝ) (n : ℕ) (i : ℤ) :
    Integrable (fun z => kernel h y n z i) field :=
  (integrable_point _ _ _).div_const _

theorem kernel_lower (w : State) (hi : i ∈ starts h y n) :
    walk i w.1 / (2*n) + kernel h y n w.2 i ≤ scaledOutput h y n w := by
  rw [starts_eq] at hi
  rw [kernel,← add_div,scaledOutput,height]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa only [profile,add_zero] using point_lower (profile w.1 0) w.2 hi

theorem kernel_attained (w : State) (h y : ℝ) (n : ℕ) :
    ∃ i ∈ starts h y n, scaledOutput h y n w =
      walk i w.1 / (2*n) + kernel h y n w.2 i := by
  obtain ⟨i,hi,he⟩ := point_max (profile w.1 0) w.2 (2*half h n) (half h n + site y n)
  rw [starts_eq]
  exact ⟨i,hi,by simp only [scaledOutput,height,he,profile,add_zero,kernel,add_div]⟩

theorem kernel_zero (w : State) (hi : 0 ∈ starts h y n) :
    kernel h y n w.2 0 ≤ scaledOutput h y n w := by
  simpa using kernel_lower w hi

end
end KPZ.Reference
