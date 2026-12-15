module

public import KPZ.Response.HistoryTests

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Harris

open scoped ENNReal

variable {F G : History → ℝ} {B : Box} {s t : ℝ≥0} {c d : ℝ}

def average (B : Box) (t : ℝ≥0) (F : History → ℝ) (r : History) :=
  ∫ u, F (r ++ u) ∂historyLaw B t

theorem Test.average (h : Test F) (B : Box) (t : ℝ≥0) : Test (Harris.average B t F) :=
  fun r => (h.comp (r ++ ·)).mean _

theorem Increasing.average (h : Increasing F) (hF : Test F) (B : Box) (t : ℝ≥0) :
    Increasing (Harris.average B t F) := by
  intro r s hrs
  exact integral_mono ((hF.comp (r ++ ·)).integrable _) ((hF.comp (s ++ ·)).integrable _)
    (fun u => h (hrs.append_right u))

theorem average_integral (B : Box) (s t : ℝ≥0) (hF : Test F) :
    (∫ r, average B t F r ∂historyLaw B s) = ∫ r, F r ∂historyLaw B (s+t) := by
  have hl := append_historyLaw B s t
  rw [← integral_preserving hl (show Measurable F from .of_discrete),
    integral_prod (fun p : History × History => F (p.1 ++ p.2))
      (hl.integrable_comp_of_integrable (hF.integrable _))]
  rfl

theorem Deficit.add (h : Deficit B s c) (k : Deficit B t d) : Deficit B (s+t) (c+d) := by
  intro F G hF hG hi hj
  rw [← average_integral B s t hF,← average_integral B s t hG,
    ← average_integral B s t (hF.mul hG)]
  have h₁ := h (hF.average B t) (hG.average B t) (hi.average hF B t) (hj.average hG B t)
  let W := average B t (fun r => F r * G r)
  have hW : Test W := (hF.mul hG).average B t
  have h₂ :
      (∫ r, average B t F r * average B t G r ∂historyLaw B s) ≤
        ∫ r, W r + d ∂historyLaw B s := by
    apply integral_mono (((hF.average _ _).mul (hG.average _ _)).integrable _)
      ((hW.integrable _).add (integrable_const _))
    intro r
    exact k (hF.comp (r ++ ·)) (hG.comp (r ++ ·))
      (fun _ _ hl => hi (hl.append_left r)) (fun _ _ hl => hj (hl.append_left r))
  rw [integral_add (hW.integrable _) (integrable_const _),integral_const,
    probReal_univ,one_smul] at h₂
  exact h₁.trans ((add_le_add h₂ le_rfl).trans_eq (by unfold W; ring))

theorem Deficit.multiple (h : Deficit B t d) (m : ℕ) : Deficit B (m*t) (m*d) := by
  induction m with
  | zero => simpa using short B 0
  | succ m ih =>
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.add h

/-- Harris inequality for ordered Poisson words.  The quadratic error for
a short time interval vanishes after summing over equal subdivisions. -/
theorem positive (B : Box) (t : ℝ≥0) (hF : Test F) (hG : Test G)
    (hi : Increasing F) (hj : Increasing G) :
    (∫ r, F r ∂historyLaw B t) * (∫ r, G r ∂historyLaw B t) ≤
      ∫ r, F r * G r ∂historyLaw B t := by
  let A := ∫ r, F r * G r ∂historyLaw B t
  have hl : Tendsto (fun m : ℕ => A + (B.card*(t:ℝ))^2 / (m:ℝ)) atTop (𝓝 A) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop ((B.card*(t:ℝ))^2)).const_add A
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h := (short B (t/m)).multiple m
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ≥0) ≠ 0),NNReal.coe_div,NNReal.coe_natCast,
    show (m:ℝ)*(B.card*((t:ℝ)/m))^2 = (B.card*(t:ℝ))^2/m by field_simp] at h
  exact h hF hG hi hj

theorem negative (B : Box) (t : ℝ≥0) (hF : Test F) (hG : Test G)
    (hi : Increasing F) (hj : Decreasing G) :
    (∫ r, F r * G r ∂historyLaw B t) ≤
      (∫ r, F r ∂historyLaw B t) * (∫ r, G r ∂historyLaw B t) := by
  have h := positive B t hF hG.complement hi (fun _ _ h => sub_le_sub_left (hj h) _)
  simp only [mul_sub,mul_one] at h
  rw [integral_sub (integrable_const _) (hG.integrable _),
    integral_sub (hF.integrable _) ((hF.mul hG).integrable _),integral_const,probReal_univ,one_smul] at h
  linarith only [h]

variable {U V : History → ℝ≥0∞}

private theorem real_test (h : ∀ r, U r ≤ 1) : Test (fun r => (U r).toReal) :=
  fun r => ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top (h r)).trans_eq
    ENNReal.toReal_one⟩

private theorem real_mean (B : Box) (t : ℝ≥0) (h : ∀ r, U r ≤ 1) :
    ENNReal.ofReal (∫ r, (U r).toReal ∂historyLaw B t) = ∫⁻ r, U r ∂historyLaw B t := by
  rw [ofReal_integral_eq_lintegral_ofReal ((real_test h).integrable _)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun r => ENNReal.ofReal_toReal
    ((h r).trans_lt ENNReal.one_lt_top).ne

theorem negative_lintegral (B : Box) (t : ℝ≥0) (hU : ∀ r, U r ≤ 1) (hV : ∀ r, V r ≤ 1)
    (hi : Increasing U) (hj : Decreasing V) :
    (∫⁻ r, U r * V r ∂historyLaw B t) ≤
      (∫⁻ r, U r ∂historyLaw B t) * (∫⁻ r, V r ∂historyLaw B t) := by
  have hm : ∀ r, U r * V r ≤ 1 := fun r =>
    (mul_le_mul_left (hU r) _).trans (by simpa using hV r)
  rw [← real_mean _ _ hm,← real_mean _ _ hU,← real_mean _ _ hV,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.toReal_mul]
  exact ENNReal.ofReal_le_ofReal (negative B t (real_test hU) (real_test hV)
    (fun _ _ h => ENNReal.toReal_mono ((hU _).trans_lt ENNReal.one_lt_top).ne (hi h))
    (fun _ _ h => ENNReal.toReal_mono ((hV _).trans_lt ENNReal.one_lt_top).ne (hj h)))

end Harris

end Response

end
end KPZ
