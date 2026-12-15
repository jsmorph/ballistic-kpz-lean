module

public import KPZ.SchurGram.Sort

@[expose] public section

namespace KPZ.Schur

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set Matrix Triangle
variable {n m : ℕ} {u : ℝ} {f : Fin n → ℝ → ℝ} {x : Row n}

variable {g : Fin n → ℝ → ℝ}

theorem det_permuted (f : Fin n → ℝ → ℝ) (x : Row n) (σ : Equiv.Perm (Fin n)) :
    (columns f (permute σ x)).det = (σ.sign : ℤ) * (columns f x).det := by
  rw [permute_apply,← Equiv.Perm.sign_symm]
  exact Matrix.det_permute' σ.symm (columns f x)

theorem det_vanishes (f : Fin n → ℝ → ℝ) (hx : ¬Function.Injective x) :
    (columns f x).det = 0 := by
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i,j,h,hij⟩ := hx
  exact Matrix.det_zero_of_column_eq hij (fun k => congrArg (f k) h)

def product (f g : Fin n → ℝ → ℝ) (x : Row n) :=
  (∏ i, g i (x i)) * (columns f x).det

theorem sum_product (f g : Fin n → ℝ → ℝ) (x : Row n) :
    ∑ σ : Equiv.Perm (Fin n), product f g (permute σ x) = (columns f x).det * (columns g x).det := by
  rw [Matrix.det_apply' (columns g x),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have he : ∏ i, g i (permute σ x i) = ∏ i, columns g x (σ i) i := by
    rw [← Equiv.prod_comp σ (fun i => g i (permute σ x i))]
    simp only [permute_apply,Function.comp_apply,Equiv.symm_apply_apply,columns,Matrix.of_apply]
  rw [product,det_permuted,he]
  ring

theorem continuous_product (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    Continuous (product f g) := by
  apply Continuous.mul
  · exact continuous_finsetProd _ fun i _ => (hg i).comp (continuous_apply i)
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j => (hf i).comp (continuous_apply j)

theorem andreief (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) (u : ℝ) :
    (∫ x in Ordered n u, (columns f x).det * (columns g x).det) =
      (Matrix.of fun i j => ∫ t in Icc 0 u, f i t * g j t).det := by
  have hp := continuous_product hf hg
  have hz : ∀ x, ¬Function.Injective x → product f g x = 0 := by
    intro x hx
    rw [product,det_vanishes f hx,mul_zero]
  have h₁ := sorted_integral hp hz u
  have h₂ := integral_columns hf hg (fun _ => 0) (fun _ => u)
  have h₃ (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) :
      IntegrableOn (fun x => product f g (permute σ x)) (Ordered n u) := by
    have hc : Continuous (fun x => product f g (permute σ x)) := by
      simp_rw [permute_apply]
      exact hp.comp (continuous_pi fun i => continuous_apply _)
    apply (hc.continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0 : Row n)) (b := fun _ => u))).mono_set
    exact fun _ h => ⟨fun i => (h.2 i).1,fun i => (h.2 i).2⟩
  simp_rw [← sum_product]
  rw [integral_finsetSum _ h₃,← h₁]
  refine h₂.trans (congrArg Matrix.det ?_)
  ext i j
  simp only [Matrix.of_apply,mul_comm]

theorem gram (hf : ∀ i, Continuous (f i)) (u : ℝ) :
    (∫ x in Ordered n u, (columns f x).det^2) =
      (Matrix.of fun i j => ∫ t in Icc 0 u, f i t * f j t).det := by
  simpa only [sq] using andreief hf hf u

end
end KPZ.Schur
