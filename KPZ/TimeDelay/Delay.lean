module

public import KPZ.TimeDelay.Reach

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Fields.Contact


variable {α D k K A B N R : ℝ} {l : ℕ} {t : ℝ≥0} {ω η : Slice}

def Bound (α : ℝ) (t : ℝ≥0) (l : ℕ) (R E : ℝ) (ω η : Slice) :=
  ∀ i : ℤ, |(i:ℝ)| ≤ R → ∀ j : ℤ, |(j:ℝ)| ≤ R →
    ∃ a b : ℕ, passageScore i j ω = ↑a ∧ passageScore i j η = ↑b ∧
      (speed*(l*(t:ℝ))-b)/realScale α t ≤ (speed*t-a)/realScale α t + E

theorem bound (hl : 1 ≤ l) (hK : 0 < K) (hk : K ≤ k*l) (ht : 0 < t)
    (h : Between (t:ℝ) R k K (A*realScale α t) ω)
    (g : Between (l*(t:ℝ)) R k K (B*realScale α t) η)
    (h₀ : K * (2*R)^2 / t + A*realScale α t < speed*t)
    (h₁ : K * (2*R)^2 / (l*(t:ℝ)) + B*realScale α t < speed*(l*(t:ℝ))) :
    Bound α t l R (A+B) ω η := by
  intro i hi j hj
  have hl' : 0 < (l:ℝ) := by exact_mod_cast zero_lt_one.trans_le hl
  have ht' := NNReal.coe_pos.mpr ht
  obtain ⟨a,ha⟩ := reachable h hK ht' h₀ hi hj
  obtain ⟨b,hb⟩ := reachable g hK (mul_pos hl' ht') h₁ hi hj
  refine ⟨a,b,ha,hb,?_⟩
  have hx := (h i hi j hj).1
  have hy := (g i hi j hj).2
  rw [score0_eq ha] at hx
  rw [score0_eq hb] at hy
  have he : K*((j:ℝ)-i)^2/(l*(t:ℝ)) ≤ k*((j:ℝ)-i)^2/t := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by
      rw [div_le_iff₀ hl',mul_right_comm k]
      exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)) ht'.le
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (realScale_pos α t)]
  linarith

theorem sharp_delay (ha : 0 < α) (ha' : α < 1/2) (hD : 0 < D) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ᶠ t : ℝ≥0 in atTop,
      ∃ E F : Set Slice, MeasurableSet E ∧ MeasurableSet F ∧
        (clocks t).real E ≤ 1/N^10 ∧ (clocks (l*t)).real F ≤ 1/N^10 ∧
        ∀ ω ∉ E, ∀ η ∉ F, Bound α t l (D*N*realSpan α t) (C*log N^2) ω η := by
  obtain ⟨k,K,hk,hK,h⟩ := comparison ha ha'
  obtain ⟨l,hl⟩ := exists_nat_ge (max 1 (K/k))
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl
  have hl' : 1 ≤ l := by exact_mod_cast hl₁
  have hkl : K ≤ k*l := by rw [mul_comm]; exact (div_le_iff₀ hk).mp hl₂
  obtain ⟨A,hA,h₀⟩ := h D hD 1 le_rfl
  obtain ⟨B,hB,h₁⟩ := h D hD l hl'
  simp only [Nat.cast_one,one_mul] at h₀
  refine ⟨l,hl',A+B,add_pos hA hB,?_⟩
  filter_upwards [h₀,h₁] with N hn hn'
  have hu := below ha ha' (le_refl 1) D K A N
  simp only [Nat.cast_one,one_mul] at hu
  filter_upwards [hn,hn',hu,below ha ha' hl' D K B N,eventually_gt_atTop 0]
    with t hu₁ hu₂ hv₁ hv₂ ht
  refine ⟨_,_,(measurable_between _ _ _ _ _).compl,(measurable_between _ _ _ _ _).compl,
    hu₁,hu₂,?_⟩
  intro ω hω η hη
  rw [add_mul]
  exact bound hl' hK hkl ht (not_not.mp hω) (not_not.mp hη) hv₁ hv₂

end
end KPZ.TimeDelay
