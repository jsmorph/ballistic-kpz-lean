module

public import KPZ.Mixing.Quadratic

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles

def Earlier (a : ℝ) (φ : Line → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (l r θ : ι → ℝ),
    (∀ i, l i ≤ a ∧ r i ≤ a) ∧ φ = fun f => ∑ i, θ i * gap (l i) (r i) f

def extend (φ : Line → ℝ) (θ a b : ℝ) (f : Line) := φ f + θ * gap a b f

def characteristic (σ : LineLaw) (φ : Line → ℝ) :=
  ∫ f, phase (φ f) ∂(σ : Measure Line)

def weighted (σ : LineLaw) (φ X : Line → ℝ) :=
  ∫ f, phase (φ f) * (X f : ℂ) ∂(σ : Measure Line)

variable {a b c : ℝ} {φ X : Line → ℝ} {σ : LineLaw}

theorem Earlier.zero (a : ℝ) : Earlier a 0 :=
  ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,fun _ => 0,by simp,by ext; simp⟩

theorem Earlier.measurable (h : Earlier a φ) : Measurable φ := by
  obtain ⟨ι,_,l,r,θ,_,rfl⟩ := h
  fun_prop

theorem Earlier.mono (h : Earlier a φ) (hab : a ≤ b) : Earlier b φ := by
  obtain ⟨ι,_,l,r,θ,hx,he⟩ := h
  exact ⟨ι,_,l,r,θ,fun i => ⟨(hx i).1.trans hab,(hx i).2.trans hab⟩,he⟩

theorem Earlier.extend (h : Earlier a φ) (θ : ℝ) (hab : a ≤ b) :
    Earlier b (extend φ θ a b) := by
  obtain ⟨ι,_,l,r,x,hx,rfl⟩ := h
  refine ⟨Option ι,inferInstance,(fun i => i.elim a l),(fun i => i.elim b r),
    (fun i => i.elim θ x),?_,?_⟩
  · rintro (_|i)
    · exact ⟨hab,le_rfl⟩
    · exact ⟨(hx i).1.trans hab,(hx i).2.trans hab⟩
  funext f
  rw [Fintype.sum_option,add_comm]
  rfl

theorem Earlier.scaled (h : Earlier a φ) (t : ℝ) : Earlier a (fun f => t * φ f) := by
  obtain ⟨ι,_,l,r,x,hx,rfl⟩ := h
  refine ⟨ι,inferInstance,l,r,(fun i => t*x i),hx,?_⟩
  funext f
  simp only [Finset.mul_sum,mul_assoc]

theorem Earlier.cancel (h : Earlier a φ) (hm : MeanTest σ) (hab : a < b) :
    weighted σ φ (gap a b) = 0 := by
  obtain ⟨ι,_,l,r,θ,hx,rfl⟩ := h
  exact hm a b hab l r θ hx

@[simp] theorem extend_self (φ : Line → ℝ) (θ a : ℝ) : extend φ θ a a = φ := by
  ext f
  simp [extend,gap]

theorem extend_add (φ : Line → ℝ) (θ a b c : ℝ) :
    extend (extend φ θ a b) θ b c = extend φ θ a c := by
  ext f
  simp only [extend,gap]
  ring

theorem characteristic_le (σ : LineLaw) (φ : Line → ℝ) : ‖characteristic σ φ‖ ≤ 1 := by
  apply le_trans (norm_integral_le_integral_norm _)
  simp

theorem weighted_error (h : Measurable φ) (hi : Integrable X (σ : Measure Line)) (v : ℝ) :
    ‖weighted σ φ X - characteristic σ φ * v‖ ≤
      ∫ f, |X f-v| ∂(σ : Measure Line) := by
  rw [weighted,characteristic,← integral_mul_const,
    ← integral_sub (phase_integrable_mul h hi) ((phase_integrable h).mul_const (v:ℂ))]
  apply norm_integral_le_of_norm_le (hi.sub (integrable_const _)).abs
  apply ae_of_all
  intro f
  rw [← mul_sub,norm_mul,norm_phase,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem weighted_variation (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (hφ : Measurable φ) (a : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => weighted σ φ (variationSum a (T/n) n)) atTop
      (𝓝 (characteristic σ φ * ↑(second σ 1*T))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (variation_error h hm hl a hT)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [dist_eq_norm]
  exact weighted_error hφ ((variation_mem h hm (by positivity) _ _).integrable (by norm_num)) _


theorem weighted_sum (h : RegularLaw σ) (hφ : Measurable φ) (a t : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, weighted σ φ (square t (knot a t i))) =
      weighted σ φ (variationSum a t n) := by
  have h₁ (i) : Integrable (square t (knot a t i)) (σ : Measure Line) := h.gap_sq _ _
  simp only [weighted,variationSum,Complex.ofReal_sum,Finset.mul_sum]
  exact (integral_finsetSum _ (fun i _ => phase_integrable_mul hφ (h₁ i))).symm

end
end KPZ.Mixing
