module

public import KPZ.Brownian.Derivative
public import KPZ.Mixing.Law

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Mixing

variable {σ : LineLaw} {a b : ℝ} {ι : Type}

def earlier (a : ℝ) (x : ι → ℝ) (f : Line) (i : ι) : ℝ := f (x i) - f a

@[fun_prop]
theorem earlier_continuous (a : ℝ) (x : ι → ℝ) : Continuous (earlier a x) := by
  unfold earlier
  fun_prop

variable [Fintype ι]

def highest [Nonempty ι] (v u : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => u i - v i

@[fun_prop]
theorem highest_continuous [Nonempty ι] (v : ι → ℝ) : Continuous (highest v) := by
  have h := Continuous.finset_sup' (f := fun i (u : ι → ℝ) => u i - v i)
    Finset.univ_nonempty (fun i _ => (continuous_apply i).sub continuous_const)
  have he : Finset.univ.sup' Finset.univ_nonempty
      (fun i (u : ι → ℝ) => u i - v i) = highest v :=
    funext fun u => Finset.sup'_apply _ _ u
  exact he ▸ h

def MaxTest (σ : LineLaw) : Prop :=
  ∀ a b : ℝ, a < b → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x v : ι → ℝ),
    (∀ i, x i ≤ a) → ∀ s : ℝ,
    let F := fun f => max s (highest v (earlier a x f)) * Mixing.gap a b f
    Integrable F (σ : Measure Line) ∧ (∫ f, F f ∂(σ : Measure Line)) = 0

theorem MaxTest.test [Nonempty ι] (h : MaxTest σ) (hr : RegularLaw σ)
    (hab : a < b) (x : ι → ℝ) (hx : ∀ i, x i ≤ a)
    {g : (ι → ℝ) → ℂ} (hg : Continuous g) (hb : ∀ u, ‖g u‖ ≤ 1) :
    (∫ f, g (earlier a x f) * (Mixing.gap a b f : ℂ) ∂(σ : Measure Line)) = 0 := by
  have hi := (hr.mem_gap a b).integrable (by norm_num)
  apply boxes_test (earlier_continuous a x).measurable (measurable_gap a b) hi _ hg.measurable hb
  intro v
  have he : earlier a x ⁻¹' Set.Iic v = {f | highest v (earlier a x f) ≤ 0} := by
    ext f
    simp [highest, Finset.sup'_le_iff, Pi.le_def]
  rw [he]
  exact threshold ((highest_continuous v).comp (earlier_continuous a x)).measurable
    (measurable_gap a b) hi (fun s => (h a b hab x v hx s).1) (fun s => (h a b hab x v hx s).2)

theorem MaxTest.mean_test (h : MaxTest σ) (hr : RegularLaw σ) : MeanTest σ := by
  intro a b hab ι _ l r θ he
  cases isEmpty_or_nonempty ι with
  | inl h₀ =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, integral_complex_ofReal]
    exact_mod_cast hr.mean_gap a b
  | inr h₁ =>
    let x := Sum.elim l r
    let g := fun u : ι ⊕ ι → ℝ => Complex.exp (Complex.I *
      (↑(∑ i, θ i * (u (.inr i) - u (.inl i))) : ℂ))
    have hg : Continuous g := by unfold g; fun_prop
    have hx (i) : x i ≤ a := by
      cases i with
      | inl i => exact (he i).1
      | inr i => exact (he i).2
    have h₀ := h.test hr hab x hx hg (fun u => (Complex.norm_exp_I_mul_ofReal _).le)
    simpa only [g,x,earlier,Sum.elim_inl,Sum.elim_inr,sub_sub_sub_cancel_right,Mixing.gap] using h₀

end
end KPZ.Brownian
