module

public import KPZ.Interpolation.Line

@[expose] public section

namespace KPZ.Interpolation

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section

variable {x y : ℝ}

/-- Pair the two linear interpolants by the same uniform rounding variable.
Each pair has weight times distance at most the distance before rounding. -/
theorem weights (h : Int.fract x ≤ Int.fract y) :
    (1-Int.fract y)*|(⌊x⌋:ℝ)-⌊y⌋| ≤ |x-y| ∧
    (Int.fract y-Int.fract x)*|(⌊x⌋:ℝ)-(⌊y⌋+1:ℤ)| ≤ |x-y| ∧
    Int.fract x*|((⌊x⌋+1:ℤ):ℝ)-(⌊y⌋+1:ℤ)| ≤ |x-y| := by
  have hx := Int.fract_nonneg x
  have hy := (Int.fract_lt_one y).le
  have hx' := Int.self_sub_floor x
  have hy' := Int.self_sub_floor y
  push_cast
  rw [add_sub_add_right_eq_sub]
  rcases le_or_gt ⌊x⌋ ⌊y⌋ with hl|hl
  · have ha : (⌊x⌋:ℝ) ≤ ⌊y⌋ := by exact_mod_cast hl
    rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos
      (by linarith : (⌊x⌋:ℝ)-(⌊y⌋+1) ≤ 0),abs_of_nonpos (by linarith : x-y ≤ 0)]
    have hb := mul_le_mul_of_nonneg_left (show Int.fract y-Int.fract x ≤ 1 by linarith)
      (sub_nonneg.mpr ha)
    refine ⟨?_,?_,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (hx.trans h)]
    · linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (h.trans hy))]
  have ha : (⌊y⌋:ℝ)+1 ≤ ⌊x⌋ := by exact_mod_cast hl
  rw [abs_of_nonneg (by linarith : 0 ≤ (⌊x⌋:ℝ)-⌊y⌋),abs_of_nonneg (sub_nonneg.mpr ha),
    abs_of_nonneg (by linarith : 0 ≤ x-y)]
  have hd : 1 ≤ (⌊x⌋:ℝ)-⌊y⌋ := by linarith
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hd (hx.trans h)]
  · linarith [mul_le_mul_of_nonneg_right (show Int.fract y-Int.fract x ≤ 1 by linarith)
      (sub_nonneg.mpr ha)]
  linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (h.trans hy))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : ℝ≥0∞} {w B : ℝ} {f g : ℤ → Ω → ℝ}

def Pairs (μ : Measure Ω) (p : ℝ≥0∞) (x y w B : ℝ) (f g : ℤ → Ω → ℝ) :=
  ∀ i j : ℤ, Corner x i → Corner y j → ∀ a, 0 ≤ a → a ≤ w → a*|(i:ℝ)-j| ≤ w*|x-y| →
    eLpNorm (a • (f i-g j)) p μ ≤ ENNReal.ofReal B

theorem Pairs.swap (h : Pairs μ p x y w B f g) : Pairs μ p y x w B g f := by
  intro i j hi hj a ha hb hd
  rw [abs_sub_comm (i:ℝ),abs_sub_comm y] at hd
  simpa only [smul_sub,eLpNorm_sub_comm (a • f j)] using h j i hj hi a ha hb hd

theorem Pairs.ordered (h : Pairs μ p x y w B f g) (hp : 1 ≤ p) (hw : 0 ≤ w)
    (hB : 0 ≤ B) (hxy : Int.fract x ≤ Int.fract y) :
    eLpNorm (w • (line x f-line y g)) p μ ≤ ENNReal.ofReal (3*B) := by
  have hx := Int.fract_nonneg x
  have hy := (Int.fract_lt_one y).le
  obtain ⟨h₁,h₂,h₃⟩ := weights hxy
  have hb (i j : ℤ) (hi : Corner x i) (hj : Corner y j) (a : ℝ)
      (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : a*|(i:ℝ)-j| ≤ |x-y|) :=
    h i j hi hj (w*a) (mul_nonneg hw ha) (mul_le_of_le_one_right hw ha')
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd hw)
  have h₁' := hb _ _ (.inl rfl) (.inl rfl) _ (by linarith) (by linarith) h₁
  have h₂' := hb _ _ (.inl rfl) (.inr rfl) _ (by linarith) (by linarith) h₂
  have h₃' := hb _ _ (.inr rfl) (.inr rfl) _ (by linarith) (by linarith) h₃
  have he : w • (line x f-line y g) =
      (w*(1-Int.fract y)) • (f ⌊x⌋-g ⌊y⌋) +
      (w*(Int.fract y-Int.fract x)) • (f ⌊x⌋-g (⌊y⌋+1)) +
      (w*Int.fract x) • (f (⌊x⌋+1)-g (⌊y⌋+1)) := by
    funext ω
    simp only [line,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [he,show 3*B = B+B+B by ring,ENNReal.ofReal_add (by positivity) hB,
    ENNReal.ofReal_add hB hB]
  exact (eLpNorm_add_le hp).trans
    (add_le_add ((eLpNorm_add_le hp).trans (add_le_add h₁' h₂')) h₃')

theorem Pairs.bound (h : Pairs μ p x y w B f g) (hp : 1 ≤ p) (hw : 0 ≤ w) (hB : 0 ≤ B) :
    eLpNorm (w • (line x f-line y g)) p μ ≤ ENNReal.ofReal (3*B) := by
  rcases le_total (Int.fract x) (Int.fract y) with hl|hl
  · exact h.ordered hp hw hB hl
  rw [smul_sub,eLpNorm_sub_comm,← smul_sub]
  exact h.swap.ordered hp hw hB hl

end
end KPZ.Interpolation
