module

public import KPZ.Separation.Diagonal

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology
open Penalty
noncomputable section

variable {Λ i : ℕ} {x y f : ℝ} {w : ℕ → ℝ}

def level (f : ℝ) (i : ℕ) := 1/400 * f^i

theorem level_pos (hf : 0 < f) (i : ℕ) : 0 < level f i := by unfold level; positivity

theorem level_succ (f : ℝ) (i : ℕ) : level f (i+1) = f * level f i := by
  rw [level,level,pow_succ]
  ring

theorem deficit_secant (hΛ : 0 < Λ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Penalty.deficit Λ x / x ≤ Penalty.deficit Λ y / y := by
  have h : (1:ℝ) ≤ (Λ:ℝ)^10 := one_le_pow₀ (by exact_mod_cast hΛ)
  have hm : (0:ℝ) ∈ Set.Icc (-((Λ:ℝ)^10)) ((Λ:ℝ)^10) := ⟨by linarith,by linarith⟩
  have hc := (convexOn_const (v Λ) (convex_Icc _ _)).sub (shape_concave hΛ)
  have hh := hc.secant_mono hm (x := x) (y := y)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ hx.ne' (hx.trans_le hxy).ne' hxy
  simpa [Penalty.deficit,v] using hh

theorem deficit_mono (hΛ : 0 < Λ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Penalty.deficit Λ x ≤ Penalty.deficit Λ y := by
  have hn : 0 ≤ Penalty.deficit Λ y :=
    deficit_nonneg hΛ (by rw [abs_of_nonneg (hx.trans hxy)]
                          exact hy.trans (one_le_pow₀ (by exact_mod_cast hΛ)))
  rcases hx.eq_or_lt with e|h
  · rw [← e]; simpa [Penalty.deficit,v] using hn
  have hp := h.trans_le hxy
  apply le_of_mul_le_mul_right _ hp
  exact ((div_le_div_iff₀ h hp).mp (deficit_secant hΛ h hxy hy)).trans
    (mul_le_mul_of_nonneg_left hxy hn)

structure Widths (Λ : ℕ) (f : ℝ) (w : ℕ → ℝ) : Prop where
  penalty : 0 < Λ
  factor : 0 < f
  small : f < 1
  pos : ∀ i, 0 < w i
  upper : ∀ i, w i ≤ 199/200
  value : ∀ i, Penalty.deficit Λ (w i) = level f i
  outer : Penalty.deficit Λ (199/200) ≤ speed + 1

theorem widths_exist (hf : 0 < f) (hf' : f < 1) :
    ∀ᶠ Λ : ℕ in atTop, ∃ w, Widths Λ f w := by
  filter_upwards [mesh_gap,eventually_gt_atTop 0] with Λ hg hΛ
  have h : ContinuousOn (Penalty.deficit Λ) (Set.Icc 0 (199/200)) := by
    intro x hx
    have hL : (1:ℝ) ≤ (Λ:ℝ)^10 := one_le_pow₀ (by exact_mod_cast hΛ)
    have he : |x| < (Λ:ℝ)^10 := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
    exact (continuousAt_const.sub (shape_continuousAt hΛ he)).continuousWithinAt
  have hz : Penalty.deficit Λ 0 = 0 := by simp [Penalty.deficit,v]
  have hi (i : ℕ) : ∃ x : ℝ, 0 < x ∧ x ≤ 199/200 ∧ Penalty.deficit Λ x = level f i := by
    have h₁ := level_pos hf i
    have hu : level f i ≤ 1/200 := by
      unfold level
      linarith [pow_le_one₀ hf.le hf'.le (n := i)]
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num) h
      (show level f i ∈ Set.Icc (Penalty.deficit Λ 0) (Penalty.deficit Λ (199/200))
        from ⟨by linarith,hu.trans hg.1⟩)
    exact ⟨x,lt_of_le_of_ne hx.1 (by rintro rfl; linarith),hx.2,he⟩
  choose w hw using hi
  exact ⟨w,hΛ,hf,hf',fun i => (hw i).1,fun i => (hw i).2.1,fun i => (hw i).2.2,
    (hg.2 _ (by norm_num)).2⟩

namespace Widths

theorem le_one (h : Widths Λ f w) (i : ℕ) : w i ≤ 1 := (h.upper i).trans (by norm_num)

theorem anti (h : Widths Λ f w) : Antitone w := by
  apply antitone_nat_of_succ_le
  intro i
  by_contra! he
  have hv := deficit_mono h.penalty (h.pos i).le he.le (h.le_one _)
  rw [h.value,h.value,level_succ] at hv
  exact (mul_lt_of_lt_one_left (level_pos h.factor i) h.small).not_ge hv

theorem ratio (h : Widths Λ f w) (i : ℕ) : f*w i ≤ w (i+1) := by
  have hs := deficit_secant h.penalty (h.pos (i+1)) (h.anti (Nat.le_succ _)) (h.le_one i)
  rw [h.value,h.value,level_succ,div_le_div_iff₀ (h.pos _) (h.pos _)] at hs
  apply le_of_mul_le_mul_left _ (level_pos h.factor i)
  linarith

theorem lower (h : Widths Λ f w) (i : ℕ) :
    level f i * (199/200) / (speed+1) ≤ w i := by
  have hs := deficit_secant h.penalty (h.pos i) (h.upper i) (by norm_num)
  rw [h.value,div_le_div_iff₀ (h.pos _) (by norm_num)] at hs
  rw [div_le_iff₀ (by have := speed_pos; positivity),mul_comm (w i)]
  exact hs.trans (mul_le_mul_of_nonneg_right h.outer (h.pos i).le)

end Widths

end
end KPZ.Separation
