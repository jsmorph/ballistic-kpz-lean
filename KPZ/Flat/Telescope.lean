module

public import KPZ.Flat.Cancel

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

open TiltLaw (more)

def SmallStep (F : Time → Time → ℂ) :=
  ∀ a b : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ τ s t : Time, τ.val ≤ η → s.val ∈ Icc a b → t.val ∈ Icc a b →
      ‖F s (more τ t) - F (more τ s) t‖ ≤ ε*τ.val

def point (a h : Time) (i : ℕ) : Time :=
  ⟨a.val + i*h.val,add_pos_of_pos_of_nonneg a.property
    (mul_nonneg (Nat.cast_nonneg _) h.property.le)⟩

theorem point_zero (a h : Time) : point a h 0 = a := by
  apply Subtype.ext
  simp [point]

theorem point_step (a h : Time) (i : ℕ) :
    point a h (i+1) = more h (point a h i) := by
  apply Subtype.ext
  simp [point,more]
  ring

theorem SmallStep.swap {F : Time → Time → ℂ} (h : SmallStep F)
    {a b : Time} (hab : a.val < b.val) : F a b = F b a := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro δ hd
  have hp := sub_pos.mpr hab
  let ε := δ/(b.val-a.val)
  obtain ⟨η,hη,hu⟩ := h a.val b.val a.property ε (by unfold ε; positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt ((b.val-a.val)/η)
  have hn' := lt_trans (by positivity : 0 < (b.val-a.val)/η) hn
  let τ : Time := ⟨(b.val-a.val)/n,div_pos hp hn'⟩
  have ht : τ.val ≤ η := (div_le_iff₀ hn').mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ hη).mp hn).le)
  have he : n*τ.val = b.val-a.val := mul_div_cancel₀ _ hn'.ne'
  have hb : point a τ n = b := Subtype.ext (show a.val+n*τ.val = b.val by linarith)
  have hm (j : ℕ) (hj : j ≤ n) : (point a τ j).val ∈ Icc a.val b.val := by
    change a.val + j*τ.val ∈ _
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) τ.property.le),
      by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ n) τ.property.le]⟩
  let G (i : ℕ) := F (point a τ i) (point a τ (n-i))
  have hx (i : ℕ) (hi : i ∈ Finset.range n) : dist (G i) (G (i+1)) ≤ ε*τ.val := by
    rw [Finset.mem_range] at hi
    unfold G
    rw [show n-i = n-(i+1)+1 by omega,point_step a τ (n-(i+1)),point_step a τ i,
      dist_eq_norm]
    exact hu τ _ _ ht (hm i hi.le) (hm _ (Nat.sub_le _ _))
  have hy := (dist_le_range_sum_dist G n).trans
    (Finset.sum_le_card_nsmul _ _ _ hx)
  simp only [G,point_zero,Nat.sub_zero,hb,Nat.sub_self,Finset.card_range,nsmul_eq_mul] at hy
  exact hy.trans_eq (by rw [mul_left_comm,he,zero_add]; exact div_mul_cancel₀ _ hp.ne')

variable {σ : LineLaw} {P Q : FieldLaw} {m : ℕ} {l : ℝ} {β z : Fin m → ℝ}
  {ρ : ProbabilityMeasure ℝ}

def average (σ : LineLaw) (P Q : FieldLaw) (ρ : ProbabilityMeasure ℝ)
    (l : ℝ) (β z : Fin m → ℝ) (s t : Time) :=
  ∫ W, ∫ w, value l β z W (bridge s t w) ∂((σ.prod Q).prod P : Measure Double)
    ∂(ρ : Measure ℝ)

theorem pairing_left (hP : Normalized σ P) (hs : Growth σ) (Q : FieldLaw)
    (ρ : ProbabilityMeasure ℝ) (τ s t : Time) (l : ℝ) (β z : Fin m → ℝ) :
    Jump.pairing σ P Q P ρ τ s t l β z = average σ P Q ρ l β z s (more τ t) := by
  exact integral_congr_ae (ae_of_all _ fun W =>
    ((forward_law hP hs Q τ s t).comp (continuous_value l β z W).measurable).integral_eq)

theorem pairing_right (hP : Normalized σ P) (hQ : Normalized σ Q) (hs : Growth σ)
    (ha : Adjoint σ Q) (ρ : ProbabilityMeasure ℝ) (τ s t : Time)
    (h : l + ∑ i, β i = 0) (z : Fin m → ℝ) :
    Jump.pairing σ Q Q P ρ τ s t l β z = average σ P Q ρ l β z (more τ s) t := by
  exact integral_congr_ae (ae_of_all _ fun W =>
    ((ha.rewrite hP hQ hs h z W τ s t).trans
      ((backward_law hQ hs P τ s t).comp (continuous_value l β z W).measurable)).integral_eq)

theorem small_step (hP : Normalized σ P) (hQ : Normalized σ Q) (hs : Growth σ)
    (ha : Adjoint σ Q) (he : Jump.Averaged σ P Q)
    (hr : Jump.Averaging ρ) (h : l + ∑ i, β i = 0) (z : Fin m → ℝ) :
    SmallStep (average σ P Q ρ l β z) := by
  intro a b h₀ ε hε
  obtain ⟨η,hη,hu⟩ := he l β z h ρ hr a b h₀ ε hε
  refine ⟨η,hη,fun τ s t ht h₁ h₂ => ?_⟩
  rw [← pairing_left hP hs,← pairing_right hP hQ hs ha _ _ _ _ h]
  exact hu _ _ _ ht h₁ h₂

end
end KPZ.Flat
