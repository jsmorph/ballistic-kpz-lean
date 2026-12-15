module

public import KPZ.Centered.Variance

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Resample

variable {ι X : Type*} [Fintype ι] {F : (ι → X) → ℝ} {G : Set (ι → X)} {M a : ℝ}

/-- On the good event, bound all upward changes at a configuration
by a vector whose Euclidean norm is at most M. -/
def Budget (F : (ι → X) → ℝ) (G : Set (ι → X)) (M : ℝ) : Prop :=
  ∀ x ∈ G, ∃ d : ι → ℝ, (∑ i, d i ^ 2) ≤ M^2 ∧
    ∀ i, ∀ y ∈ G, (∀ j, j ≠ i → y j = x j) → F y - F x ≤ d i

def ramp (a M x : ℝ) := min 1 (max 0 ((x-a)/(4*M)))

private theorem ramp_low {x : ℝ} (hM : 0 < M) (hx : x ≤ a) : ramp a M x = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)),
    min_eq_right zero_le_one]

private theorem ramp_high {x : ℝ} (hM : 0 < M) (hx : a+4*M ≤ x) : ramp a M x = 1 := by
  apply min_eq_left
  apply le_max_of_le_right
  rw [le_div_iff₀ (by positivity : 0 < 4*M)]
  linarith

private theorem ramp_step {d x y : ℝ} (hM : 0 < M) (hd : 0 ≤ d) (he : y-x ≤ d) :
    max (ramp a M y - ramp a M x) 0 ≤ d/(4*M) := by
  have hp : 0 < 4*M := by positivity
  have h₀ := div_nonneg hd hp.le
  have h₁ : (y-a)/(4*M) ≤ d/(4*M)+(x-a)/(4*M) := by
    rw [← add_div,div_le_div_iff_of_pos_right hp]; linarith
  refine max_le (sub_le_iff_le_add.mpr ?_) h₀
  unfold ramp
  rcases le_total 1 (max 0 ((x-a)/(4*M))) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left h₀)
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (max_le (add_nonneg h₀ (le_max_left _ _))
    (h₁.trans (add_le_add le_rfl (le_max_right _ _))))

def window (F : (ι → X) → ℝ) (a M : ℝ) := {x | a-M < F x ∧ F x < a+4*M}

private theorem ramp_window {x y : ℝ} (hM : 0 < M) (he : y-x ≤ M)
    (hh : ramp a M x < ramp a M y) : a-M < x ∧ x < a+4*M := by
  constructor
  · by_contra! h
    rw [ramp_low hM (show y ≤ a by linarith),ramp_low hM (show x ≤ a by linarith)] at hh
    exact lt_irrefl _ hh
  · by_contra! h
    rw [ramp_high hM h] at hh
    exact hh.not_ge (min_le_left _ _)

variable [MeasurableSpace X]

omit [Fintype ι] in
private theorem ramp_test (a M : ℝ) (hf : Measurable F) : UnitTest (ramp a M ∘ F) := by
  exact ⟨by unfold ramp; fun_prop,
    fun _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩⟩

variable [DecidableEq ι]

private theorem increase_bound (a : ℝ) (hM : 0 < M) (hf : Measurable F)
    (hg : Budget F G M) (w : Draw ι X) :
    (∑ i, increase (ramp a M ∘ F) i w) ≤
      (window F a M).indicator 1 (pick ∅ w) / 16 +
      ∑ i : ι, (Gᶜ.indicator 1 (pick ∅ w) + Gᶜ.indicator 1 (pick {i} w)) := by
  have hn (x : ι → X) : (0 : ℝ) ≤ Gᶜ.indicator 1 x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hw := Set.indicator_nonneg (s := window F a M)
    (f := (1 : (ι → X) → ℝ)) (fun _ _ => zero_le_one) (pick ∅ w)
  by_cases h : pick ∅ w ∈ G
  case neg =>
    apply le_add_of_nonneg_of_le (div_nonneg hw (by norm_num))
    apply Finset.sum_le_sum
    intro i _
    rw [Set.indicator_of_mem (Set.mem_compl h)]
    exact ((ramp_test a M hf).increase_le i w).trans (le_add_of_nonneg_right (hn _))
  obtain ⟨d,h₁,h₂⟩ := hg _ h
  let c := (window F a M).indicator (1 : (ι → X) → ℝ) (pick ∅ w)
  have hc : 0 ≤ c := hw
  have h₃ (i : ι) : increase (ramp a M ∘ F) i w ≤
      c * d i ^ 2 / (4*M)^2 + (Gᶜ.indicator 1 (pick ∅ w) + Gᶜ.indicator 1 (pick {i} w)) := by
    by_cases hi : pick {i} w ∈ G
    case neg =>
      rw [Set.indicator_of_mem (Set.mem_compl hi)]
      exact ((ramp_test a M hf).increase_le i w).trans
        (le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (hn _)))
    apply le_add_of_le_of_nonneg _ (add_nonneg (hn _) (hn _))
    have hd : 0 ≤ d i := by simpa using h₂ i _ h (fun _ _ => rfl)
    have hm : d i ≤ M := by
      have hu := (Finset.single_le_sum (f := fun j => d j ^ 2)
        (fun j _ => sq_nonneg (d j)) (Finset.mem_univ i)).trans h₁
      nlinarith
    have hy := h₂ i _ hi (by intro j hj; simp [pick,hj])
    rcases le_or_gt (ramp a M (F (pick {i} w))) (ramp a M (F (pick ∅ w))) with he|he
    · simp only [increase,Function.comp_apply,max_eq_right (sub_nonpos.mpr he)]
      rw [sq,zero_mul]
      positivity
    have he' : c = 1 := Set.indicator_of_mem
      (show pick ∅ w ∈ window F a M from ramp_window hM (hy.trans hm) he) _
    rw [he',one_mul,← div_pow]
    exact pow_le_pow_left₀ (le_max_right _ _) (ramp_step hM hd hy) _
  apply (Finset.sum_le_sum (fun i _ => h₃ i)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
  refine add_le_add ?_ le_rfl
  change c * _ / _ ≤ c / 16
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hc]

variable (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

theorem Budget.separate (hg : Budget F G M) (hG : MeasurableSet G)
    (hM : 0 < M) (hf : Measurable F) (a : ℝ) :
    (Measure.pi μ).real {x | F x ≤ a} * (Measure.pi μ).real {x | a+4*M ≤ F x} ≤
    (Measure.pi μ).real (window F a M) / 8 +
      4 * Fintype.card ι * (Measure.pi μ).real Gᶜ := by
  have ht := ramp_test a M hf
  apply (ht.resampling μ (measurableSet_le hf measurable_const)
    (measurableSet_le measurable_const hf) (fun _ h => ramp_low hM h)
    (fun _ h => ramp_high hM h)).trans
  have hw : MeasurableSet (window F a M) :=
    (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)
  have hin (A : Set (ι → X)) (hA : MeasurableSet A) (S : Finset ι) :
      Integrable (fun w => A.indicator (1 : (ι → X) → ℝ) (pick S w)) (pairs μ) :=
    (pick_law μ S).integrable_comp_of_integrable ((integrable_const (1:ℝ)).indicator hA)
  have hev (A : Set (ι → X)) (hA : MeasurableSet A) (S : Finset ι) :
      ∫ w, A.indicator 1 (pick S w) ∂pairs μ = (Measure.pi μ).real A := by
    rw [integral_pick μ S (measurable_one.indicator hA),integral_indicator_one hA]
  have hd (i : ι) := (hin Gᶜ hG.compl ∅).add (hin Gᶜ hG.compl {i})
  have ha := (hin _ hw ∅).div_const 16
  have hb := integrable_finsetSum Finset.univ (fun i _ => hd i)
  have hincr := integrable_finsetSum Finset.univ (fun i _ => ht.int_increase μ i)
  apply (mul_le_mul_of_nonneg_left (integral_mono hincr (ha.add hb)
    (increase_bound a hM hf hg)) (show (0:ℝ) ≤ 2 by norm_num)).trans
  rw [integral_add' ha hb,integral_div,hev _ hw,integral_finsetSum _ (fun i _ => hd i)]
  simp only [integral_add' (hin Gᶜ hG.compl ∅) (hin Gᶜ hG.compl _),
    hev _ hG.compl,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end KPZ.Centered
