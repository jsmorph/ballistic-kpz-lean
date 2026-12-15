module

public import KPZ.Response.Deleted

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open ProbabilityTheory
variable {ι : Type*} {G : Finset ι} {P : ι → Probe n}

theorem power_int (B : Box) (t : ℝ≥0) (G : Finset ι) (P : ι → Probe n) (m : ℕ) :
    Integrable (fun r => (total B t G P r)^m) (Ramp.law B t n) := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((G.card:ℝ)^m)
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (total_bound _ _ _ _ _) _

theorem mixed_int (B : Box) (t : ℝ≥0) (p : Probe n)
    (G : Finset ι) (P : ι → Probe n) (m : ℕ) :
    Integrable (fun r => Probe.signal B t p r * (total B t G P r)^m) (Ramp.law B t n) := by
  apply (power_int B t G P m).mono (measurable_of_countable _).aestronglyMeasurable
  filter_upwards with r
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (centered_bound _ _ _ _ _)

theorem far_orthogonal {p : Probe n} (hp : p.region ⊆ B)
    (hs : ∀ i ∈ G, (P i).region ⊆ B) (hd : ∀ i ∈ G, p.Apart (P i)) (t : ℝ≥0) (m : ℕ) :
    (∫ r, p.signal B t r * (total B t G P r)^m ∂Ramp.law B t n) ≤ 0 := by
  rw [← integral_zero (μ := Ramp.law B t n) (G := ℝ)]
  apply swap_integral p.panel (mixed_int _ _ _ _ _ _) (integrable_const _)
  intro r
  rw [integral_zero]
  let D := B \ p.region
  let f (s : History) := hit p.success s - (historyLaw B t).real p.event
  let g (s : History) := (total B t G P (Function.update r p.panel s))^m
  have h₁ : p.value B t = f ∘ KPZ.restrict p.region := by
    funext s
    rw [Probe.value,p.hit_event]
    rfl
  have h₂ : g = g ∘ KPZ.restrict D := by
    ext1 s
    simp only [g,Function.comp_apply,total]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    unfold Probe.signal centered
    by_cases he : (P i).panel = p.panel
    · have hsub : (P i).region ⊆ D :=
        Finset.subset_sdiff.mpr ⟨hs i hi, (Or.resolve_left (hd i hi) (not_not.mpr he.symm)).symm⟩
      rw [he,Function.update_self,Function.update_self,Probe.hit_event]
      simp only [Function.comp_apply,restrict_restrict hsub]
    simp only [Function.update_of_ne he]
  have hi : IndepFun (p.value B t) g (historyLaw B t) := by
    rw [h₁,h₂]
    exact (Harris.separated hp Finset.sdiff_subset Finset.disjoint_sdiff t).comp
      Measurable.of_discrete Measurable.of_discrete
  have hh := hi.integral_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aestronglyMeasurable
  simp only [Pi.mul_apply,Probe.centered_mean,zero_mul] at hh
  simp only [Probe.signal,centered,Function.update_self]
  exact hh.le

private theorem abs_diff {v x y : ℝ} (hx : |x| ≤ v) (hy : |y| ≤ v)
    (hxy : |x-y| ≤ D) (m : ℕ) :
    |x^(m+1)-y^(m+1)| ≤ ((m:ℝ)+1)*D*v^m := by
  have hv := (abs_nonneg x).trans hx
  have hD := (abs_nonneg _).trans hxy
  induction m with
  | zero => simpa using hxy
  | succ k ih =>
    rw [show x^(k+1+1)-y^(k+1+1) = (x^(k+1)-y^(k+1))*x + y^(k+1)*(x-y)
      by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow y]
    apply (add_le_add (mul_le_mul ih hx (abs_nonneg _) (by positivity))
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy _) hxy (abs_nonneg _) (by positivity))).trans
    exact le_of_eq (by push_cast;ring)

theorem difference {x y : ℝ} (hxy : |x-y| ≤ D) (m : ℕ) :
    |x^(2*m+1)-y^(2*m+1)| ≤
      ((2*m:ℝ)+1)*D*2^(2*m)*(x^(2*m)+D^(2*m)) := by
  have hD := (abs_nonneg _).trans hxy
  have hx : |x| ≤ 2*max |x| D :=
    (le_max_left _ _).trans (by linarith [show D ≤ max |x| D from le_max_right _ _])
  have hy : |y| ≤ 2*max |x| D := by
    have hd := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at hd
    linarith [le_max_left |x| D,le_max_right |x| D]
  apply (abs_diff hx hy hxy (2*m)).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ : |x|^(2*m) = x^(2*m) := by rw [pow_mul,sq_abs,←pow_mul]
  have h₂ := pow_nonneg (abs_nonneg x) (2*m)
  rw [h₁] at h₂
  rcases le_total |x| D with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left h₂
  rw [max_eq_left h,h₁]
  exact le_add_of_nonneg_right (by positivity)

end
end KPZ.Offers
