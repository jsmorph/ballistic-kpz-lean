module

public import KPZ.MarkedRows.Independent
public import KPZ.MarkedRows.Series

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Real

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {u b δ : ℝ}

private theorem first_visit {Y : Ω → Table (n+1)} {M : ℝ} (h : Rare μ Y u δ)
    (hb : 0 < b) (hb' : b ≤ 1) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hi : ∀ z, Integrable (fun ω => partition u b (tail (Y ω)) z) μ)
    (he : ∀ z, (∫ ω, partition u b (tail (Y ω)) z ∂μ) ≤ M) (x : ℤ) :
    let G := fun ω => ∑' z, jump b x z * (hit u (Y ω 0 z)*partition u b (tail (Y ω)) z)
    Integrable G μ ∧ (∫ ω, G ω ∂μ) ≤ (4*exp 1/b)*(δ*M) := by
  let F (z : ℤ) (ω : Ω) := jump b x z * (hit u (Y ω 0 z)*partition u b (tail (Y ω)) z)
  have hm (z) : Measurable (F z) :=
    measurable_const.mul ((h.hit_measurable 0 z).mul (h.rest.partition_measurable b z))
  have hn (z ω) : 0 ≤ F z ω :=
    mul_nonneg (jump_pos _ _ _).le (mul_nonneg (hit_mem _ _).1
      (zero_le_one.trans (partition_lower _ _ _ _)))
  have hj (z) : Integrable (F z) μ :=
    ((h.factor b z).integrable_mul (h.hit_integrable 0 z) (hi z)).const_mul _
  have hk (z) : (∫ ω, F z ω ∂μ) ≤ jump b x z * (δ*M) := by
    unfold F
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (jump_pos _ _ _).le
    exact ((h.factor b z).integral_mul_eq_mul_integral (h.hit_integrable 0 z).1 (hi z).1).trans_le
      (mul_le_mul (h.hit_mean 0 z) (he z)
        (integral_nonneg (fun _ => zero_le_one.trans (partition_lower _ _ _ _))) hδ)
  obtain ⟨h₁,h₂,_⟩ := series hm hn hj hk ((jump_summable hb x).mul_right (δ*M))
  rw [tsum_mul_right] at h₂
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (jump_sum hb hb' x) (mul_nonneg hδ hM))⟩

theorem Rare.partition_mean {Y : Ω → Table n} (h : Rare μ Y u δ)
    (hb : 0 < b) (hb' : b ≤ 1) (hδ : 0 ≤ δ) (x : ℤ) :
    Integrable (fun ω => partition u b (Y ω) x) μ ∧
    (∫ ω, partition u b (Y ω) x ∂μ) ≤ (1+4*exp 1/b*δ)^n := by
  induction n generalizing x with
  | zero => simp [partition]
  | succ n ih =>
    let M := (1+4*exp 1/b*δ)^n
    have hi (z : ℤ) : Integrable (fun ω => partition u b (tail (Y ω)) z) μ :=
      (ih h.rest z).1
    have he (z : ℤ) : (∫ ω, partition u b (tail (Y ω)) z ∂μ) ≤ M :=
      (ih h.rest z).2
    obtain ⟨hj,hk⟩ := first_visit h hb hb' hδ (show 0 ≤ M by unfold M;positivity) hi he x
    simp only [partition]
    refine ⟨(hi x).add hj,?_⟩
    rw [integral_add (hi x) hj]
    exact (add_le_add (he x) hk).trans_eq (by unfold M;rw [pow_succ];ring)


private theorem mean_log {F : Ω → ℝ} {M : ℝ} (hf : Integrable F μ) (hf' : ∀ ω, 1 ≤ F ω)
    (hM : 0 < M) (he : (∫ ω, F ω ∂μ) ≤ M) :
    Integrable (fun ω => log (F ω)) μ ∧ (∫ ω, log (F ω) ∂μ) ≤ log M := by
  have hp (ω) := zero_lt_one.trans_le (hf' ω)
  have hi : Integrable (fun ω => log (F ω)) μ := by
    apply hf.mono' hf.aemeasurable.log.aestronglyMeasurable
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (log_nonneg (hf' ω))]
    exact (log_le_sub_one_of_pos (hp ω)).trans (sub_le_self _ zero_le_one)
  refine ⟨hi,?_⟩
  have h : (∫ ω, log (F ω)-log M ∂μ) ≤ ∫ ω, F ω/M-1 ∂μ := by
    apply integral_mono (hi.sub (integrable_const _)) ((hf.div_const _).sub (integrable_const _))
    intro ω
    simp only [Pi.sub_apply]
    simpa only [log_div (hp ω).ne' hM.ne'] using log_le_sub_one_of_pos (div_pos (hp ω) hM)
  rw [integral_sub hi (integrable_const _),integral_sub (hf.div_const _) (integrable_const _),
    integral_div,integral_const,integral_const,probReal_univ,one_smul,one_smul] at h
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr ((div_le_one hM).mpr he)))

theorem Rare.log_mean {Y : Ω → Table n} (h : Rare μ Y u δ)
    (hb : 0 < b) (hb' : b ≤ 1) (hδ : 0 ≤ δ) (x : ℤ) :
    Integrable (fun ω => log (partition u b (Y ω) x)) μ ∧
    (∫ ω, log (partition u b (Y ω) x) ∂μ) ≤ n * (4*exp 1/b*δ) := by
  obtain ⟨hi,he⟩ := h.partition_mean hb hb' hδ x
  obtain ⟨hj,hk⟩ := mean_log hi (fun ω => partition_lower _ _ _ _) (by positivity) he
  rw [log_pow] at hk
  exact ⟨hj,hk.trans (mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (Nat.cast_nonneg _))⟩

end
end KPZ.MarkedRows
