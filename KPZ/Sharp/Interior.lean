module

public import KPZ.Sharp.Aligned

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Junction Hull Panels Lower

def payout (g : Grid) (c : Setup) (I : ℕ → ℤ) (k : ℤ) (A B : ℝ) (ω : Inputs) (t : ℕ) :=
  bill g c (I t) (I (t+1)) k A B ω

variable {g : Grid} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}
  {J P h t u v l m H : ℕ} {M : ℕ → Marked} {I : ℕ → ℤ} {k : ℤ}
  {a : Fin g.rows} {A B : ℝ}

theorem Aligned.total (s : Aligned g c X J P h ω M I u v k a)
    (A B : ℝ) (ht : u+t < v) :
    I u ≤ I (u+t) ∧ ∑ j ∈ Finset.range t, payout g c I (k+a) A B ω (u+j) =
      bill g c (I u) (I (u+t)) (k+a) A B ω := by
  induction t with
  | zero => simp [bill]
  | succ t ih =>
    rw [← Nat.add_assoc] at ht
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have h₃ := (s.next (by omega) ht).1.le
    rw [← Nat.add_assoc]
    refine ⟨h₁.trans h₃,?_⟩
    rw [Finset.sum_range_succ,h₂,payout,← bill_split _ _ _ _ _ _ h₁ h₃]

theorem Aligned.caps (s : Aligned g c X J P h ω M I u (u+m+1) k a)
    (hu : u*h = l*H) (hv : (u+m+1)*h = (l+1)*H) :
    left g H (l,k) ≤ I u ∧ I (u+m) ≤ right g H (l,k) ∧
    (I u:ℝ) - left g H (l,k) ≤ 3*h ∧ (right g H (l,k):ℝ) - I (u+m) ≤ 3*h := by
  have hh : (4:ℝ)*J+100 ≤ h := by exact_mod_cast s.gap
  have he : (u:ℝ)*h = l*(H:ℝ) := by exact_mod_cast hu
  have hf : ((u:ℝ)+m+1)*h = ((l:ℝ)+1)*H := by exact_mod_cast hv
  have h₁ := s.time le_rfl (by omega)
  have h₂ := s.time (Nat.le_add_right u m) (Nat.lt_succ_self _)
  have h₃ := left_time g H (l,k)
  have h₄ := right_time g H (l,k)
  simp only [Int.cast_natCast,Nat.cast_add] at h₂ h₃ h₄
  have hJ := Nat.cast_nonneg (α := ℝ) J
  refine ⟨(levelTime_mono g k).mp ?_,(levelTime_mono g k).mp ?_,?_,?_⟩
  · linarith only [he,h₁,h₃]
  · linarith only [hf,h₂,h₄,hh,hJ]
  · apply le_of_mul_le_mul_left _ g.remaining
    unfold levelTime at h₁ h₃
    linarith only [h₁,h₃,he,hh,hJ,mul_le_mul_of_nonneg_right g.s_le (Nat.cast_nonneg h)]
  apply le_of_mul_le_mul_left _ g.remaining
  unfold levelTime at h₂ h₄
  linarith only [h₂,h₄,hf,hh,hJ,mul_le_mul_of_nonneg_right g.s_le (Nat.cast_nonneg h)]

theorem Aligned.compare (s : Aligned g c X J P h ω M I u (u+m+1) k a)
    (hu : u*h = l*H) (hv : (u+m+1)*h = (l+1)*H) (ha : 0 ≤ A) (B : ℝ) :
    bill g c (left g H (l,k)) (right g H (l,k)) (k+a) A B ω - 6*h*A ≤
      ∑ j ∈ Finset.range m, payout g c I (k+a) A B ω (u+j) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.caps hu hv
  obtain ⟨hi,he⟩ := s.total A B (Nat.lt_succ_self (u+m))
  rw [he,bill_split _ _ _ _ _ _ h₁ (hi.trans h₂),bill_split _ _ _ _ _ _ hi h₂]
  linarith only [bill_bound g c (k+a) A B ω h₁,bill_bound g c (k+a) A B ω h₂,
    mul_le_mul_of_nonneg_right h₃ ha,mul_le_mul_of_nonneg_right h₄ ha]

end
end KPZ.Sharp
