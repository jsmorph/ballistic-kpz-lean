module

public import KPZ.JointLaw.Brownian.Cost

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

namespace Right

variable {R : ℝ}

def rate := (gaussianReal 0 2).real (Ioi 512)

theorem rate_pos : 0 < rate := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hh
  have h := gaussianReal_absolutelyContinuous' 0 (by norm_num : (2 : ℝ≥0) ≠ 0) hh
  simp [Real.volume_Ioi] at h

def factor : ℝ → ℝ := (Iic (512:ℝ)).indicator (fun _ => exp rate)

@[fun_prop] theorem measurable_factor : Measurable factor :=
  measurable_const.indicator measurableSet_Iic

theorem mean_factor : (∫ x, factor x ∂gaussianReal 0 2) ≤ 1 := by
  rw [factor,integral_indicator_const _ measurableSet_Iic,← compl_Ioi,
    measureReal_compl measurableSet_Ioi,probReal_univ,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg rate) (exp_pos _).le).trans
  rw [← exp_add,neg_add_cancel,exp_zero]

theorem integrable_factor : Integrable factor (gaussianReal 0 2) :=
  (integrable_const _).indicator measurableSet_Iic

def active (a R z : ℝ) (g : Line) (j : ℕ) : Set Line :=
  {f | size a R z j f ≤ 64 ∧ size a R z (j+1) g ≤ 64}

open Classical in
def step (a R z : ℝ) (g : Line) (j : ℕ) (f : Line) : ℝ :=
  if f ∈ active a R z g j then factor (increment a R z j f) else 1

def capital (a R z : ℝ) (g : Line) (n : ℕ) (f : Line) :=
  ∏ i : Fin n, step a R z g i.val f

@[fun_prop] theorem measurable_size (a R z : ℝ) (j : ℕ) : Measurable (size a R z j) := by
  unfold size
  fun_prop

theorem measurable_active (a R z : ℝ) (g : Line) (n : ℕ) :
    MeasurableSet (active a R z g n) :=
  (measurableSet_le (measurable_size a R z n) measurable_const).inter (MeasurableSet.const _)

@[fun_prop] theorem measurable_step (a R z : ℝ) (g : Line) (n : ℕ) :
    Measurable (step a R z g n) := by
  classical
  exact Measurable.ite (measurable_active _ _ _ _ _) (by fun_prop) measurable_const

@[fun_prop] theorem measurable_capital (a R z : ℝ) (g : Line) (n : ℕ) :
    Measurable (capital a R z g n) := by unfold capital;fun_prop

theorem capital_nonneg (a R z : ℝ) (g : Line) (n : ℕ) (f : Line) :
    0 ≤ capital a R z g n f := by
  apply Finset.prod_nonneg
  intro i _
  unfold step
  split
  · exact Set.indicator_nonneg (fun x _ => exp_nonneg _) _
  exact zero_le_one

theorem pin_agree (ha : 0 < a) (hR : 2 ≤ R) (z : ℝ) (g : Line) (n : ℕ) :
    ((active a R z g n).indicator (capital a R z g n)) ∘ Jump.pin z (z+clock a R n) =
       (active a R z g n).indicator (capital a R z g n) := by
  let A := Jump.pin z (z+clock a R n)
  have hn := clock_nonneg ha hR n
  have hz : z ≤ z + clock a R n := by linarith
  funext f
  have h₀ (j : ℕ) (hj : j ≤ n) :
      A f (z+clock a R j) = f (z+clock a R j) - f z :=
    Jump.pin_inside ⟨le_add_of_nonneg_right (clock_nonneg ha hR _),
      add_le_add_right ((clock_strict ha hR).monotone hj) _⟩ f
  have hs (j : ℕ) (hj : j ≤ n) : size a R z j (A f) = size a R z j f := by
    unfold size Drift.gap
    rw [h₀ _ hj,show A f z = _ from Jump.pin_inside (left_mem_Icc.mpr hz) f]
    ring_nf
  have he (j : ℕ) (hj : j ≤ n) : A f ∈ active a R z g j ↔ f ∈ active a R z g j := by
    simp only [active,mem_ofPred_eq,hs _ hj]
  have hc : capital a R z g n (A f) = capital a R z g n f := by
    apply Finset.prod_congr rfl
    intro i _
    have hi : increment a R z i.val (A f) = increment a R z i.val f := by
      unfold increment Drift.gap
      rw [h₀ _ i.isLt,h₀ _ i.isLt.le,sub_sub_sub_cancel_right]
    by_cases hf : f ∈ active a R z g i.val
    · simp [step,hi,hf,(he i.val i.isLt.le).mpr hf]
    simp [step,hf,mt (he i.val i.isLt.le).mp hf]
  classical
  change (active a R z g n).indicator _ (A f) = _
  simp only [Set.indicator_apply,he _ le_rfl,hc]

theorem capital_mean (h : Brownian.Law σ 2) (ha : 0 < a) (hR : 2 ≤ R)
    (z : ℝ) (g : Line) (n : ℕ) :
    Integrable (capital a R z g n) (σ : Measure Line) ∧
      (∫ f, capital a R z g n f ∂(σ : Measure Line)) ≤ 1 := by
  induction n with
  | zero =>
    rw [show capital a R z g 0 = fun _ => 1 by funext; simp [capital]]
    exact ⟨integrable_const _,by simp⟩
  | succ n ih =>
    let A := (active a R z g n).indicator (capital a R z g n)
    let B := factor ∘ increment a R z n
    let W := capital a R z g n
    have hA : Integrable A (σ : Measure Line) := ih.1.indicator (measurable_active _ _ _ _ _)
    have hB : Integrable B (σ : Measure Line) :=
      (increment_law h ha hR z n).integrable_comp_of_integrable integrable_factor
    have hI : IndepFun A B (σ : Measure Line) := by
      have h₁ := Jump.pin_gap_indep h (le_add_of_nonneg_right (a:=z) (clock_nonneg ha hR n))
        (add_le_add_right (clock_strict ha hR (Nat.lt_succ_self n)).le _)
      have h₂ := h₁.comp ((measurable_capital a R z g n).indicator (measurable_active a R z g n))
        (ψ:=fun x => factor ((√(clock a R (n+1)-clock a R n))⁻¹*x)) (by fun_prop)
      rw [pin_agree ha hR] at h₂
      exact h₂
    have hS : capital a R z g (n+1) = (A * B) + (W - A) := by
      funext f
      simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,W,A,capital,Fin.prod_univ_castSucc,
        Fin.val_castSucc,Fin.val_last]
      by_cases hf : f ∈ active a R z g n
      · simp [hf,step,B,capital]
      simp [hf,step]
    have hAB := hI.integrable_mul hA hB
    rw [hS]
    refine ⟨hAB.add (ih.1.sub hA),?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hAB (ih.1.sub hA)]
    simp only [Pi.sub_apply]
    rw [integral_sub ih.1 hA,
      hI.integral_mul_eq_mul_integral hA.aestronglyMeasurable hB.aestronglyMeasurable]
    have hb : (∫ f, B f ∂(σ : Measure Line)) ≤ 1 := by
      rw [(increment_law h ha hR z n).hasLaw.integral_comp integrable_factor.aestronglyMeasurable]
      exact mean_factor
    have hn : 0 ≤ ∫ f, A f ∂(σ : Measure Line) := integral_nonneg
      (Set.indicator_nonneg (fun f _ => capital_nonneg _ _ _ _ _ _))
    change _ + ((∫ f, W f ∂(σ : Measure Line)) - _) ≤ _
    linarith [show (∫ f, W f ∂(σ : Measure Line)) ≤ 1 from ih.2, mul_le_mul_of_nonneg_left hb hn]

end Right

end
end KPZ.JointLaw.Branch
