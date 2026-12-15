module

public import KPZ.JointLaw.Brownian.SmallGap

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

theorem same_past (a z t : ℝ) (ω : Tri Line) :
    past z t ω ∈ survives a z t ↔ ω ∈ survives a z t := by
  simp only [survives,mem_ofPred_eq]
  exact forall_congr' fun _ => forall_congr' fun hx => by rw [pos_past z hx.1 hx.2]

theorem thin_survival (h : Brownian.Law σ 2) (a z : ℝ) (ht : 0 < t) :
    (triple (σ : Measure Line)).real (survives a z (2*t) ∩ pos z (2*t) ⁻¹' thin a t) ≤
      (triple (σ : Measure Line)).real (survives a z t) * (1/16) := by
  let μ := triple (σ : Measure Line)
  let ν := μ.map (past z t)
  let B := survives a z t
  let S := {w : Tri Line × Tri ℝ | w.1 ∈ B ∧ pos z t w.1 + w.2 ∈ thin a t}
  have hB := measurable_survives a z t
  have hm : MeasurableSet S := (hB.preimage measurable_fst).inter
    ((thin_measurable _ _).preimage (((continuous_pos _ _).measurable.comp measurable_fst).add
      measurable_snd))
  have hd := decompose h z ht.le (show t ≤ 2*t by linarith)
  rw [show 2*t-t=t by ring] at hd
  have hp : MeasurePreserving (past z t) μ ν :=
    ⟨measurable_lift (Jump.measurable_pin _ _),rfl⟩
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  have hs : (ν.prod (triple (normal t))).real S ≤ ν.real B * (1/16) :=
    slice_le hm hB (fun _ hw => hw.1) (fun x _ => le_trans
      (measureReal_mono fun _ hw => hw.2) (thin_step _ ht _))
  rw [← hp.measureReal_preimage hB.nullMeasurableSet,
    show past z t ⁻¹' B = B from Set.ext (same_past a z t),
    ← hd.measureReal_preimage hm.nullMeasurableSet] at hs
  apply le_trans _ hs
  refine measureReal_mono ?_
  rintro ω ⟨hω,hw⟩
  refine ⟨(same_past a z t ω).mpr (fun s hs => hω s ⟨hs.1,by linarith [hs.2]⟩),?_⟩
  change pos z t (past z t ω) + step z t (2*t) ω ∈ thin a t
  rw [pos_past z ht.le le_rfl,← pos_add]
  exact hw

theorem survival_step (h : Brownian.Law σ 2) (ha : 0 < a) (z : ℝ) (ht : 0 < t) :
    (triple (σ : Measure Line)).real (survives a z (2*t)) ≤
      (triple (σ : Measure Line)).real (survives a z t) * (1/16) + 16*a^3/(√t/32)^3 := by
  let B := survives a z (2*t)
  let S := pos z (2*t) ⁻¹' thin a t
  have hs : MeasurableSet S := (thin_measurable _ _).preimage (continuous_pos _ _).measurable
  have hb : MeasurableSet B := measurable_survives _ _ _
  have hu : 0 < 2*t := by positivity
  rw [← measureReal_inter_add_sdiff (s := B) hs]
  refine add_le_add (thin_survival h a z ht) ?_
  have hp : 0 < √t/32 := by positivity
  rw [le_div_iff₀ (by positivity),← smul_eq_mul,← setIntegral_const]
  have hi := integrable_level h a z hu.le
  apply le_trans _ (survive_mean h ha z hu.le)
  refine (setIntegral_mono_on integrableOn_const hi.integrableOn (hb.diff hs) ?_).trans
    (setIntegral_mono_set hi.integrableOn ?_ (Eventually.of_forall (fun _ hw => hw.1)))
  · intro ω hω
    have hc := (hω.1 (2*t) (right_mem_Icc.mpr hu.le)).trans (show a ≤ 2*a by linarith)
    have hh : barrier (pos z (2*t) ω) < 2*a-√t/32 :=
      lt_of_not_ge fun hg => hω.2 ⟨hg,hc⟩
    obtain ⟨hl,hr⟩ := max_lt_iff.mp hh
    unfold level vandermonde
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hp.le (by linarith))
      (by linarith) hp.le (mul_nonneg (by linarith) (by linarith))
  filter_upwards [ae_restrict_mem hb] with ω hω
  exact level_nonneg ((hω _ (right_mem_Icc.mpr hu.le)).trans (by linarith))

theorem survival (h : Brownian.Law σ 2) (ha : 0 < a) (z : ℝ) (ht : 0 < t) :
    (triple (σ : Measure Line)).real (survives a z t) ≤ 16777216 * a^3/(√t)^3 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/a^2) (by norm_num : (1:ℝ)<2)
  induction n generalizing t with
  | zero =>
    rw [pow_zero,div_lt_one (by positivity)] at hn
    have he : √t ≤ a := (sqrt_lt' ha).mpr hn |>.le
    apply measureReal_le_one.trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (sqrt_nonneg _) he 3,show 0 < a^3 by positivity]
  | succ n ih =>
    have hu : 0 < t/2 := by positivity
    have hh := ih hu (by rw [pow_succ _ n] at hn; rw [div_right_comm];linarith)
    have hi := survival_step h ha z hu
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hi
    refine hi.trans ((add_le_add_left (mul_le_mul_of_nonneg_right hh (by norm_num : 0 ≤ (1:ℝ)/16))
      _).trans ?_)
    have he : √t ≤ 2*√(t/2) := by
      nlinarith [sq_sqrt ht.le,sq_sqrt hu.le,sqrt_nonneg t,sqrt_nonneg (t/2)]
    have hp := pow_le_pow_left₀ (sqrt_nonneg _) he 3
    rw [mul_pow] at hp
    field_simp
    linarith only [hp,show 0 < √(t/2)^3 by positivity]

end
end KPZ.JointLaw.Branch
