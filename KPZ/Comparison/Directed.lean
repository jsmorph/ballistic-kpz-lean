module

public import KPZ.Comparison.Insertion

@[expose] public section

namespace KPZ.Comparison

open Filter MeasureTheory Penalty
noncomputable section

variable {n m : ℕ} {T : ℝ} {ν : Measure (Level n)} [IsProbabilityMeasure ν]

def square (m : ℕ) := Finset.Icc ((0,0) : Point) ((m:ℤ),(m:ℤ))

theorem square_covers (m : ℕ) : Covers (square m) (0,0) (m,m) := by
  intro z hz
  simp only [Inside] at hz
  rw [square,Finset.mem_Icc]
  exact ⟨⟨by exact_mod_cast hz.1.le,by exact_mod_cast hz.2.2.1.le⟩,
    ⟨by exact_mod_cast hz.2.1.le,by exact_mod_cast hz.2.2.2.le⟩⟩

theorem optimum_le_upRight (m : ℕ) (f : Point → ℝ) :
    optimum (0,0) (m,m) f ≤ upRight m f := by
  obtain ⟨l,h,he⟩ := optimum_max (0,0) (m,m) f
  rw [he]
  have hc : Chain m l := ⟨fun y hy => square_covers m (h.1 y hy),h.ordered⟩
  exact hc.le_upRight f

def directed (ν : Measure (Level n)) (m : ℕ) :=
  ∫ x, upRight m (field x) ∂copies (square m) ν

theorem Layers.directed (h : Layers n T ν) (hm : 0 < m) :
    rate T*m - 2^n/16 ≤ Comparison.directed ν m := by
  have hab : Before (0,0) (m,m) := by simp [Before,hm]
  have hl := h.lower hab (square_covers m)
  have he : shape (0,0) (m,m) = m := by simp [shape,merit]
  rw [he] at hl
  exact hl.trans (integral_mono Integrable.of_finite Integrable.of_finite
    fun x => optimum_le_upRight m (field x))

theorem Layers.small (h : Layers n T ν) {A D : ℝ}
    (ha : A < 1/65536)
    (hu : ∀ᶠ m : ℕ in atTop, Comparison.directed ν m ≤ A*m+D) : T < 1 := by
  by_contra! ht
  obtain ⟨m,hm,hf,hl⟩ := (hu.and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((D+2^n/16)/(1/65536-A)))))).exists
  have h₁ := (h.directed hf).trans hm
  rw [rate,min_eq_left ht] at h₁
  linarith [(div_lt_iff₀ (sub_pos.mpr ha)).mp hl]

end
end KPZ.Comparison
