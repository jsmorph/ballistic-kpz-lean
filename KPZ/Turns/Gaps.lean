module

public import KPZ.Turns.Connecting

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

variable {a : ℝ} {n h : ℕ} {x y : ℤ}

@[fun_prop] theorem costGap_measurable (h : ℕ) (a : ℝ) (x y : ℤ) :
    Measurable (costGap h a x y) := by unfold costGap; fun_prop

theorem costGap_integrable (h : ℕ) (a : ℝ) (x y : ℤ) :
    Integrable (costGap h a x y) (clocks h) :=
  ((Q0_integrable h x y).pos_part).div_const _

theorem costGap_bound (ha : 0 < a) (h : ℕ) (x y : ℤ) (ξ : Slice) :
    costGap h a x y ξ ≤ speed*h/a := by
  unfold costGap Q0
  rw [NNReal.coe_natCast]
  exact div_le_div_of_nonneg_right (max_le (sub_le_self _ (score0_nonneg _ _ _))
    (mul_nonneg speed_pos.le (Nat.cast_nonneg _))) ha.le

theorem costGap_mean (ha : 0 < a) (hh : 0 < h) (x y : ℤ) :
    (∫ ξ, costGap h a x y ξ ∂clocks h) ≤ (B h (y-x)+beta h*exp 1)/a := by
  have he := integral_preserving (relabel_clocks (Equiv.addRight x) h)
    (costGap_measurable h a 0 (y-x))
  have hs (ξ : Slice) : costGap h a 0 (y-x) (relabel (Equiv.addRight x) ξ) =
      costGap h a x y ξ := by
    simp [costGap,Q0,score0,score_shift]
  simp_rw [hs] at he
  rw [he]
  unfold costGap
  rw [integral_div]
  apply div_le_div_of_nonneg_right _ ha.le
  let Z := fun ξ : Slice => exp (1/beta h * ((seed 0 ξ:ℝ)-speed*h))
  have hb := beta_pos h
  have hi : Integrable Z (clocks h) := by
    simpa only [NNReal.coe_natCast] using seed_centered_integrable (one_div_pos.mpr hb).le h
  apply le_trans (b := ∫ ξ, Q0 h 0 (y-x) ξ + beta h * Z ξ ∂clocks h)
  · apply integral_mono_ae ((Q0_integrable _ _ _).pos_part)
      ((Q0_integrable _ _ _).add (hi.const_mul _))
    filter_upwards [finite_depth h] with ξ hd
    have hZ : 0 < Z ξ := exp_pos _
    apply max_le
    · exact le_add_of_nonneg_right (mul_pos hb hZ).le
    have hz : (seed 0 ξ:ℝ)-speed*h ≤ beta h * Z ξ := by
      rw [← div_le_iff₀' hb]
      unfold Z
      rw [one_div,← div_eq_inv_mul]
      linarith [add_one_le_exp (((seed 0 ξ:ℝ)-speed*h)/beta h)]
    simp only [Pi.add_apply,Q0,NNReal.coe_natCast]
    linarith only [hz,score0_le_seed (hd 0) (y-x)]
  rw [integral_add (Q0_integrable _ _ _) (hi.const_mul _),Q0_mean,sub_zero,integral_const_mul]
  have hh' : (0:ℝ≥0)<h := by exact_mod_cast hh
  have hZ : (∫ ξ, Z ξ ∂clocks h) ≤ exp 1 := by
    simpa only [NNReal.coe_natCast] using seed_cost_mgf hh'
  exact add_le_add_right (mul_le_mul_of_nonneg_left hZ hb.le) _

namespace Strip

variable (R : Strip) (s : Bool)

theorem linkCosts_measurable (h : ℕ) (a : ℝ) (q : Pair) :
    Measurable (R.linkCosts s h a q) := by
  have h₁ : Measurable (fun ξ : Gaps => costGap h a 0 (R.x₀ s q) ξ.1.1) :=
    (costGap_measurable _ _ _ _).comp measurable_fst.fst
  have h₂ : Measurable (fun ξ : Gaps => costGap h a (R.x₁ s q) (R.x₂ s q) ξ.1.2) :=
    (costGap_measurable _ _ _ _).comp measurable_fst.snd
  have h₃ : Measurable (fun ξ : Gaps => costGap h a (R.x₃ s q) 0 ξ.2) :=
    (costGap_measurable _ _ _ _).comp measurable_snd
  exact (h₁.add h₂).add h₃

theorem linkCosts_joint (h : ℕ) (a : ℝ) :
    Measurable (Function.uncurry (R.linkCosts s h a)) := by
  exact measurable_from_prod_countable_right
    (f := Function.uncurry (R.linkCosts s h a)) (R.linkCosts_measurable s h a)

theorem selected_observation :
    Measurable (fun ω : Sample => (R.runs s ω.1,ω.2)) :=
  ((R.runs_law 0 s).measurable.comp measurable_fst).prodMk measurable_snd

theorem gapsTotal_measurable (h : ℕ) (a : ℝ) : Measurable (R.gapsTotal s h a) := by
  have hm := (R.linkCosts_joint s h a).comp (R.selected_observation s)
  simp only [Function.comp_def,Function.uncurry_apply_pair] at hm
  unfold gapsTotal
  exact hm

theorem gapsTotal_integrable (ha : 0 < a) (n h : ℕ) :
    Integrable (R.gapsTotal s h a) (experiment n h) := by
  apply (integrable_const (speed*h/a + speed*h/a + speed*h/a)).mono
    (R.gapsTotal_measurable _ _ _).aestronglyMeasurable
  filter_upwards with ω
  rw [norm_of_nonneg (R.gapsTotal_nn s ha _ _)]
  exact le_trans (add_le_add (add_le_add (costGap_bound ha _ _ _ _) (costGap_bound ha _ _ _ _))
    (costGap_bound ha _ _ _ _)) (le_norm_self _)

theorem link_mean (h : ℕ) (a : ℝ) (q : Pair)
    (hb : ∀ x y : ℤ, |y-x| ≤ 2*R.w → (∫ ξ, costGap h a x y ξ ∂clocks h) ≤ η) :
    (∫ ξ, R.linkCosts s h a q ξ ∂gaps h) ≤ 3*η := by
  let f := costGap h a 0 (R.x₀ s q)
  let g := costGap h a (R.x₁ s q) (R.x₂ s q)
  let l := costGap h a (R.x₃ s q) 0
  have hf : Integrable f (clocks h) := costGap_integrable _ _ _ _
  have hg : Integrable g (clocks h) := costGap_integrable _ _ _ _
  have hl : Integrable l (clocks h) := costGap_integrable _ _ _ _
  have he : Integrable (fun ω : Panels => f ω.1+g ω.2) (panels h) :=
    (hf.comp_fst _).add (hg.comp_snd _)
  obtain ⟨h₁,h₂,h₃⟩ := R.gap_lengths s q
  change (∫ ξ : Gaps, (f ξ.1.1+g ξ.1.2)+l ξ.2 ∂(panels h).prod (clocks h)) ≤ _
  rw [integral_add (he.comp_fst _) (hl.comp_snd _),integral_fun_fst (fun ω : Panels => f ω.1+g ω.2),
    integral_fun_snd,panels,integral_add (hf.comp_fst _) (hg.comp_snd _),integral_fun_fst,integral_fun_snd]
  simp only [probReal_univ,one_smul]
  exact (add_le_add (add_le_add (hb _ _ (by simpa using h₁)) (hb _ _ h₂))
    (hb _ _ (by simpa using h₃))).trans (le_of_eq (by ring))

theorem gapsTotal_mean (ha : 0 < a) (n h : ℕ)
    (hb : ∀ x y : ℤ, |y-x| ≤ 2*R.w → (∫ ξ, costGap h a x y ξ ∂clocks h) ≤ η) :
    (∫ ω, R.gapsTotal s h a ω ∂experiment n h) ≤ 3*η := by
  have hi := R.gapsTotal_integrable s ha n h
  rw [integral_prod _ hi]
  apply le_trans (integral_mono hi.integral_prod_left (integrable_const (3*η))
    (fun ω => R.link_mean s h a (R.runs s ω) hb))
  simp

end Strip

end
end KPZ.Turns
