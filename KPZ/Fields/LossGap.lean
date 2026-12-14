module

public import KPZ.Fields.Global

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {v a f M A ε : ℝ}

/-- The lower bound in (cr-growth). -/
def SuperlinearLoss : Prop :=
  ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ y z : ℝ, 0 < y → y ≤ z → z ≤ 1 →
    c * (z/y)^(1+η) * loss y ≤ loss z

theorem maxSpeed_one : 1 ≤ maxSpeed := by
  unfold maxSpeed
  linarith [exp_pos 1]

theorem loss_nn (ha : 0 ≤ a) (ha' : a ≤ 1) : 0 ≤ loss a :=
  loss_nonneg (by rwa [abs_of_nonneg ha])

theorem loss_increase (ha : 0 ≤ a) (h : a ≤ v) (hv : v ≤ 1) : loss a ≤ loss v :=
  loss_mono ⟨ha,h.trans hv⟩ ⟨ha.trans h,hv⟩ h

private theorem loss_gap_raw (hM : 0 ≤ M) (ha : 0 < a)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hv : v ≤ 1) (hav : 2*a ≤ v)
    (h : M*(a-f) ≤ maxSpeed*v) :
    a * ((M+1)*loss a - M*loss f) ≤ (1+maxSpeed)*v*loss (2*a) := by
  have ht := hav.trans hv
  have h₀ := loss_nn ha.le (by linarith)
  have h₁ := loss_increase ha.le (show a ≤ 2*a by linarith) ht
  have h₂ := h₀.trans h₁
  have h₃ := mul_le_mul (by linarith : a ≤ v) h₁ h₀ (by linarith)
  have hgap : a * (M*(loss a-loss f)) ≤ maxSpeed*v*loss (2*a) := by
    rcases le_or_gt a f with hl|hl
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha.le
        (mul_nonpos_of_nonneg_of_nonpos hM (sub_nonpos.mpr (loss_increase ha.le hl hf'))))
        (mul_nonneg (mul_nonneg maxSpeed_pos.le (by linarith)) h₂)
    have he := loss_convex.secant_mono_aux1 (show f ∈ Set.Icc (-1 : ℝ) 1 from
      ⟨by linarith,hf'⟩) (show 2*a ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith,ht⟩) hl
      (by linarith)
    have he' : a*(loss a-loss f) ≤ (a-f)*loss (2*a) := by
      linarith only [he,mul_nonneg (sub_nonneg.mpr hl.le) h₀]
    linarith only [mul_le_mul_of_nonneg_left he' hM,mul_le_mul_of_nonneg_right h h₂]
  linarith only [h₃,hgap]

private theorem SuperlinearLoss.small_slope (hg : SuperlinearLoss) (hε : 0 < ε) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ a v : ℝ, 0 < a → 2*A*a ≤ v → v ≤ 1 →
      (1+maxSpeed)*v*loss (2*a) ≤ a * (ε*loss v) := by
  obtain ⟨c,η,hc,hη,h⟩ := hg
  have he := (tendsto_rpow_atTop hη).const_mul_atTop (mul_pos hε hc)
  obtain ⟨A,hA,h₀⟩ := ((eventually_ge_atTop 2).and
    (he.eventually_ge_atTop (2*(1+maxSpeed)))).exists
  refine ⟨A,hA,?_⟩
  intro a v ha hav hv
  have ha' : 0 < 2*a := by positivity
  have h₁ : 2*a ≤ v := by nlinarith
  have hv' := ha'.trans_le h₁
  have h₂ : A ≤ v/(2*a) := (le_div_iff₀ ha').mpr (by linarith)
  have h₃ := h₀.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by linarith) h₂ hη.le) (mul_pos hε hc).le)
  have h₄ := h _ _ ha' h₁ hv
  rw [rpow_add (div_pos hv' ha'),rpow_one] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_pos ha hε).le
  have h₆ : a*ε*(c*(v/(2*a)*(v/(2*a))^η)*loss (2*a)) =
      ε*c*(v/(2*a))^η * (v*loss (2*a))/2 := by field_simp
  rw [h₆] at h₅
  linarith only [h₅,mul_le_mul_of_nonneg_right h₃
    (mul_nonneg hv'.le (loss_nn ha'.le (h₁.trans hv)))]

theorem SuperlinearLoss.gap (hg : SuperlinearLoss) (hε : 0 < ε) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ M a f v : ℝ, 0 ≤ M → 0 ≤ a → 0 ≤ f → f ≤ 1 → v ≤ 1 →
      2*A*a ≤ v → M*(a-f) ≤ maxSpeed*v →
      (M+1)*loss a - M*loss f ≤ ε*loss v := by
  obtain ⟨A,hA,h⟩ := hg.small_slope hε
  refine ⟨A,hA,?_⟩
  intro M a f v hM ha hf hf' hv hav hh
  rcases ha.eq_or_lt with rfl|ha
  · rw [loss_zero,mul_zero]
    exact (sub_nonpos.mpr (mul_nonneg hM (loss_nn hf hf'))).trans
      (mul_nonneg hε.le (loss_nn (by linarith) hv))
  exact le_of_mul_le_mul_left
    ((loss_gap_raw hM ha hf hf' hv (by nlinarith) hh).trans (h _ _ ha hav hv)) ha

theorem loss_scaled (ha : 0 ≤ a) (hav : a ≤ v) (hv : v ≤ 1) :
    v * loss a ≤ a * loss v := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [loss_zero]
  have h := (div_le_div_iff₀ ha (ha.trans_le hav)).mp (loss_secant ha hav hv)
  linarith

private theorem source_loss (hM : maxSpeed ≤ M) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    M * loss (maxSpeed*v/M) ≤ maxSpeed*loss v := by
  have hp := maxSpeed_pos.trans_le hM
  have h₁ : maxSpeed*v/M ≤ v := by
    rw [div_le_iff₀ hp,mul_comm maxSpeed]
    exact mul_le_mul_of_nonneg_left hM hv
  have h₂ := loss_scaled (div_nonneg (mul_nonneg maxSpeed_pos.le hv) hp.le) h₁ hv'
  rcases hv.eq_or_lt with rfl|hv
  · simp [loss_zero]
  apply le_of_mul_le_mul_left _ hv
  have h₃ := mul_le_mul_of_nonneg_left h₂ hp.le
  rw [← mul_assoc M (_/M),mul_div_cancel₀ _ hp.ne'] at h₃
  linarith

def GapEstimate (M A α d : ℝ) : Prop :=
  ∀ a f v : ℝ, 0 ≤ a → 0 ≤ f → 0 ≤ v → v ≤ 1 → 2*A*a ≤ v →
    |M*f - (M+1)*a| ≤ maxSpeed*v →
      a ≤ 1/2 ∧ f ≤ 1/2 ∧
      (1+α)*(M+1)*loss a - (1-α)*M*loss f + α*M*loss (maxSpeed*v/M) ≤ d/2*loss v

theorem gap_estimate (hg : SuperlinearLoss) {d : ℝ} (hd : 0 < d) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ M : ℝ, 8*maxSpeed ≤ M →
      ∃ α : ℝ, 0 < α ∧ α ≤ 1/2 ∧ GapEstimate M A α d := by
  obtain ⟨A,hA,h⟩ := hg.gap (show 0 < d/4 by positivity)
  refine ⟨A,hA,?_⟩
  intro M hM
  have hm : 1 ≤ M := by linarith [maxSpeed_one]
  have hp : 0 < 2*(M+1)+maxSpeed := by linarith [maxSpeed_pos]
  let α := min (1/2) (d/4 / (2*(M+1)+maxSpeed))
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ 1/2 := min_le_left _ _
  have h₀ : α*(2*(M+1)+maxSpeed) ≤ d/4 := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨α,hα,hα',?_⟩
  intro a f v ha hf hv hv' hav he
  have h₁ : a ≤ 1/4 := by nlinarith
  have h₂ := abs_le.mp he
  have h₃ : f ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm)
    linarith only [h₂.2,hM,mul_le_mul_of_nonneg_left hv' maxSpeed_pos.le,
      mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ M+1),hm,maxSpeed_one]
  refine ⟨by linarith,h₃,?_⟩
  have h₄ := h M a f v (by linarith) ha hf (by linarith) hv' hav (by linarith)
  have h₅ := loss_nn hv hv'
  have h₆ := loss_increase ha (show a ≤ v by nlinarith) hv'
  have h₇ := source_loss (by linarith [maxSpeed_pos] : maxSpeed ≤ M) hv hv'
  have he' := (mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ 1-α)).trans
    (mul_le_of_le_one_left (mul_nonneg (show 0 ≤ d/4 by positivity) h₅) (by linarith))
  linarith only [he',mul_le_mul_of_nonneg_left h₆ (show 0 ≤ 2*α*(M+1) by positivity),
    mul_le_mul_of_nonneg_left h₇ hα.le,mul_le_mul_of_nonneg_right h₀ h₅]

end
end KPZ.Fields
