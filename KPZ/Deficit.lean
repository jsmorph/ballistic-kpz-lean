module

public import KPZ.Speed

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal
noncomputable section

def second (t : ℝ≥0) := ∫ ω, (seed 0 ω : ℝ)^2 ∂clocks t

theorem second_nonneg (t : ℝ≥0) : 0 ≤ second t :=
  integral_nonneg fun _ => sq_nonneg _

theorem second_seed (t : ℝ≥0) (x : ℤ) :
    ∫ ω, (seed x ω : ℝ)^2 ∂clocks t = second t := by
  have hf : Measurable (fun n : ℕ => (n : ℝ)^2) := .of_discrete
  rw [← integral_map (measurable_seed x).aemeasurable hf.aestronglyMeasurable,
    seed_stationary,integral_map (measurable_seed 0).aemeasurable hf.aestronglyMeasurable]
  rfl

theorem integral_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hi : Integrable Y μ) (hi2 : Integrable (fun ω => Y ω ^ 2) μ) (c : ℝ) :
    ∫ ω, (c - Y ω)^2 ∂μ = c^2 - 2*c * (∫ ω, Y ω ∂μ) + ∫ ω, Y ω ^ 2 ∂μ := by
  simp_rw [sub_sq]
  have h : Integrable (fun ω => c^2 - 2*c*Y ω) μ :=
    (integrable_const _).sub (hi.const_mul _)
  rw [integral_add h hi2, integral_sub (integrable_const _) (hi.const_mul (2*c)),
    integral_const_mul,integral_const,probReal_univ,one_smul]

theorem integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hi : Integrable Y μ) (hi2 : Integrable (fun ω => Y ω ^ 2) μ) :
    (∫ ω, Y ω ∂μ)^2 ≤ ∫ ω, Y ω ^ 2 ∂μ := by
  have h := integral_nonneg (μ := μ) (fun ω => sq_nonneg ((∫ x, Y x ∂μ) - Y ω))
  rw [integral_square hi hi2] at h
  linarith

def gap (b : ℝ) (ω : Slice) := max 0 (b - seed 0 ω)

def deficit (t : ℝ≥0) (b : ℝ) := ∫ ω, gap b ω ^ 2 ∂clocks t

theorem gap_integrable (t : ℝ≥0) (b : ℝ) : Integrable (gap b) (clocks t) := by
  apply (integrable_const (max 0 b)).mono' (by unfold gap; fun_prop)
  refine Eventually.of_forall fun ω => ?_
  unfold gap
  rw [Real.norm_of_nonneg (le_max_left ..)]
  exact max_le_max le_rfl (sub_le_self b (Nat.cast_nonneg _))

theorem gap_sq_integrable (t : ℝ≥0) (b : ℝ) :
    Integrable (fun ω => gap b ω ^ 2) (clocks t) := by
  refine (integrable_const ((max 0 b)^2)).mono'
    ((gap_integrable t b).aestronglyMeasurable.pow 2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
    (sub_le_self b (Nat.cast_nonneg _))) _

theorem deficit_add (s t : ℝ≥0) (b : ℝ) :
    deficit (s+t) (b + mean t) ≤ deficit s b + second t := by
  let F (ω : Slice) := gap (b + mean t) ω ^ 2
  have hi := gap_sq_integrable (s+t) (b + mean t)
  have hj : Integrable (fun p => F (join p)) ((clocks s).prod (clocks t)) :=
    (join_clocks s t).integrable_comp_of_integrable hi
  unfold deficit
  rw [← integral_preserving (join_clocks s t) (f := F) (by unfold F gap; fun_prop),
    integral_prod _ hj]
  have hb : Integrable (fun ω => gap b ω ^ 2 + second t) (clocks s) :=
    (gap_sq_integrable s b).add (integrable_const _)
  suffices h : (∫ ω, ∫ η, F (join (ω,η)) ∂clocks t ∂clocks s) ≤
      ∫ ω, gap b ω ^ 2 + second t ∂clocks s by
    rwa [integral_add (gap_sq_integrable s b) (integrable_const _),integral_const,
      probReal_univ,one_smul] at h
  apply integral_mono_ae hj.integral_prod_left hb
  filter_upwards [seed_continue s t 0, hj.prod_right_ae] with ω hω hfi
  obtain ⟨y,hy⟩ := hω
  let c := gap b ω + mean t
  have hi2 : Integrable (fun η => (c - seed y η)^2) (clocks t) := by
    simp_rw [sub_sq]
    exact ((integrable_const _).sub ((seed_integrable t y).const_mul _)).add
      (seed_pow_integrable t y 2)
  calc
    _ ≤ ∫ η, (c - seed y η)^2 ∂clocks t := by
      apply integral_mono_ae hfi hi2
      filter_upwards [hy] with η h
      have hsum : (seed 0 ω : ℝ) + seed y η ≤ seed 0 (join (ω,η)) := by exact_mod_cast h
      change max 0 (b + mean t - (seed 0 (join (ω,η)) : ℝ)) ^ 2 ≤ _
      rcases max_choice (0 : ℝ) (b + mean t - seed 0 (join (ω,η))) with e|e
      · rw [e,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
      · have he := le_max_left (0 : ℝ) (b + mean t - seed 0 (join (ω,η)))
        rw [e] at he ⊢
        apply pow_le_pow_left₀ he
        unfold c gap
        linarith only [hsum, le_max_right (0 : ℝ) (b - seed 0 ω)]
    _ ≤ _ := by
      rw [integral_square (seed_integrable t y) (seed_pow_integrable t y 2),mean_seed,second_seed]
      unfold c
      nlinarith [sq_nonneg (mean t)]

theorem deficit_blocks (s t : ℝ≥0) (n : ℕ) :
    deficit (t + n*s) (n * mean s) ≤ (n : ℝ) * second s := by
  induction n with
  | zero =>
    have e (ω : Slice) : gap 0 ω = 0 := by
      simp [gap]
    simp [deficit,e]
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,add_mul,one_mul,one_mul,one_mul,← add_assoc]
    exact (deficit_add _ _ _).trans (add_le_add_left ih _)

end
end KPZ
