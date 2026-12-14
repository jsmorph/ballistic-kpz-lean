module

public import KPZ.PressureBlocks.Events
public import KPZ.Fields.MeanBounds

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Intervals Equilibrium Real

theorem real_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

variable {t : ℝ≥0} {a : ℝ} {x y : ℤ} {ω : Slice}

theorem offer_score (hd : FiniteDepth ω x) :
    ω ∈ offer t x y a ↔ ∃ k : ℕ, (k : WithBot ℕ) ≤ passageScore x y ω ∧ speed*t-k < a := by
  simp only [offer,Set.mem_ofPred_eq,Reversal.score_threshold hd]
  exact ⟨fun ⟨D,k,h,h'⟩ => ⟨k,⟨D,h⟩,h'⟩, fun ⟨k,⟨D,h⟩,h'⟩ => ⟨D,k,h,h'⟩⟩

theorem offers_singleton (t : ℝ≥0) (x y : ℤ) (a : ℝ) :
    offers t {x} {y} a = offer t x y a := by
  ext; simp [offers]

theorem offers_symmetry (e : SpatialSymmetry) (t : ℝ≥0) (S U : Set ℤ) (a : ℝ) :
    (clocks t).real (offers t S U a) = (clocks t).real (offers t (e.site '' S) (e.site '' U) a) := by
  have h := relabel_clocks e.site t
  have hr := reverse_clocks t
  have he := hr.comp h
  rw [← hr.measureReal_preimage (offers_measurable _ (e.site '' S) _ _).nullMeasurableSet,
      ← he.measureReal_preimage (offers_measurable _ _ _ _).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [regular_ae t,h.quasiMeasurePreserving.ae (regular_ae t),
    hr.quasiMeasurePreserving.ae (finite_depth t),he.quasiMeasurePreserving.ae (finite_depth t)]
    with ω hω hω' hd hd'
  simp only [Function.comp_apply] at hd'
  simp only [Set.mem_preimage,offers,Set.mem_ofPred_eq,Set.exists_mem_image,
    offer_score (hd _),offer_score (hd' _),Function.comp_apply,e.passage_eq hω hω']

theorem offer_shift (t : ℝ≥0) (x y b : ℤ) (a : ℝ) :
    (clocks t).real (offer t x y a) = (clocks t).real (offer t (x+b) (y+b) a) := by
  have h := relabel_clocks (Equiv.addRight b) t
  rw [← h.measureReal_preimage (offer_measurable _ _ _ _).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [finite_depth t,h.quasiMeasurePreserving.ae (finite_depth t)]
    with ω hd hd'
  simp only [Set.mem_preimage,offer_score (hd _),offer_score (hd' _),score_shift]

theorem offer_prob (t : ℝ≥0) (x y : ℤ) (a : ℝ) :
    (clocks t).real (offer t x y a) = (clocks t).real (offer t 0 |y-x| a) := by
  rw [offer_shift t x y (-x),add_neg_cancel,← sub_eq_add_neg]
  rcases le_total 0 (y-x) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  have he := offers_symmetry (reflection 0) t {0} {y-x} a
  simp only [Set.image_singleton,offers_singleton] at he
  change _ = (clocks t).real (offer t (0-0) (0-(y-x)) a) at he
  simpa using he

theorem offer_of_Q0 (hd : FiniteDepth ω x) (ha : a ≤ speed*t) (h : Q0 t x y ω < a) :
    ω ∈ offer t x y a := by
  cases hp : passageScore x y ω using WithBot.recBotCoe with
  | bot =>
    simp [Q0,score0,hp] at h
    exact (ha.not_gt h).elim
  | coe k =>
    rw [Q0,score0_eq hp] at h
    exact (offer_score hd).mpr ⟨k,hp.ge,h⟩

theorem offer_half (ht : 0 < t) (ha : 0 < a) (ha' : a ≤ speed*t)
    (hb : B t (y-x) + beta t * exp 1 ≤ a/2) :
    1/2 ≤ (clocks t).real (offer t x y a) := by
  rw [offer_prob]
  rw [← B_abs] at hb
  let p := (clocks t).real {ω | Q0 t 0 |y-x| ω < a-0}
  have h := mean_from_lower ht ha.le (le_refl (0 : ℝ)) (le_refl p)
  have hp : 1/2 ≤ p := by
    apply le_of_mul_le_mul_right _ ha
    linarith
  refine hp.trans (real_mono_ae ?_)
  filter_upwards [finite_depth t] with ω hd hw
  apply offer_of_Q0 (hd _) ha'
  simpa using (show Q0 t 0 |y-x| ω < a-0 from hw)


theorem offers_reverse (hw : ω ∈ offer t x y a) :
    reverse ω ∈ offer t (y-1) x a ∪ offer t y x a ∪ offer t (y+1) x a := by
  obtain ⟨D,k,h,hk⟩ := hw
  have hb := (Reversal.bracket_entry (ω D) x y (k+1)).mpr (Or.inl (Or.inr h))
  rw [Reversal.finite_reversal] at hb
  rcases (Reversal.bracket_entry (reverse ω D) y x (k+1)).mp hb with (h'|h')|h'
  · exact Or.inl (Or.inl ⟨D,k,Reversal.leg_mono h' (Nat.le_succ _),hk⟩)
  · exact Or.inl (Or.inr ⟨D,k,h',hk⟩)
  · exact Or.inr ⟨D,k,Reversal.leg_mono h' (Nat.le_succ _),hk⟩

theorem offers_start {m : ℝ≥0} {C u : ℝ} (hm : 0 < m) (ht : 0 < t) (ht' : (t : ℝ) ≤ C*m)
    (x : ℤ) (U : Set ℤ) :
    (clocks t).real (offers t {x} U (-u)) ≤ exp (C - u / beta m) := by
  rw [offers_symmetry (translation (-x)),Set.image_singleton]
  have he : (translation (-x)).site x = 0 := add_neg_cancel _
  rw [he,exp_sub,le_div_iff₀' (exp_pos _)]
  let z := 1/beta m
  let Z := fun ω : Slice => exp (z * ((seed 0 ω : ℝ)-speed*t))
  have hz : 0 < z := one_div_pos.mpr (beta_pos m)
  have hz' : Integrable Z (clocks t) := seed_centered_integrable hz.le _
  have hZ : 0 ≤ᵐ[clocks t] Z := Filter.Eventually.of_forall (fun _ => (exp_pos _).le)
  have hp : pressure z * t ≤ C := by
    have hC := nonneg_of_mul_nonneg_left (t.coe_nonneg.trans ht') (NNReal.coe_pos.mpr hm)
    have h : (m : ℝ) * pressure z ≤ 1 := normalizedPressure_le hm
    calc
      _ ≤ pressure z * (C*m) := mul_le_mul_of_nonneg_left ht' (pressure_nonneg hz.le)
      _ = C*(m * pressure z) := by ring
      _ ≤ C := mul_le_of_le_one_right hC h
  refine le_trans (mul_le_mul_of_nonneg_left (real_mono_ae ?_) (exp_pos _).le)
    ((mul_meas_ge_le_integral_of_nonneg hZ hz' _).trans
    ((centeredMGF_le hz.le ht).trans (exp_monotone hp)))
  filter_upwards [finite_depth t] with ω hd hw
  obtain ⟨x',hx,y,_,D,k,⟨p,hl,_,he'⟩,hk⟩ := hw
  have : x' = 0 := hx
  subst x'
  have hs := Nat.cast_le (α := ℝ) |>.mpr (he'.trans (hl.le_best.trans ((hd 0).le_seed D)))
  apply exp_monotone
  rw [div_eq_inv_mul]
  unfold z
  rw [one_div]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (beta_pos _)).le
  linarith

theorem offers_finish {m : ℝ≥0} {C u : ℝ} (hm : 0 < m) (ht : 0 < t) (ht' : (t : ℝ) ≤ C*m)
    (S : Set ℤ) (y : ℤ) :
    (clocks t).real (offers t S {y} (-u)) ≤ 3*exp (C - u / beta m) := by
  let F := fun x => offers t {x} S (-u)
  have h : offers t S {y} (-u) ⊆ reverse ⁻¹' (F (y-1) ∪ F y ∪ F (y+1)) := by
    rintro ω ⟨x,hx,y',hy,hw⟩
    have : y' = y := hy
    subst y'
    rcases offers_reverse hw with (h'|h')|h'
    · exact Or.inl (Or.inl ⟨_,rfl,x,hx,h'⟩)
    · exact Or.inl (Or.inr ⟨_,rfl,x,hx,h'⟩)
    · exact Or.inr ⟨_,rfl,x,hx,h'⟩
  apply (measureReal_mono h (measure_ne_top _ _)).trans
  have hf (x) : MeasurableSet (F x) := offers_measurable _ _ _ _
  rw [(reverse_clocks t).measureReal_preimage (((hf _).union (hf _)).union (hf _)).nullMeasurableSet]
  apply (measureReal_union_le _ _).trans
  have h' (x) : (clocks t).real (F x) ≤ exp (C - u / beta m) := offers_start hm ht ht' x _
  linarith [measureReal_union_le (μ := clocks t) (F (y-1)) (F y),h' (y-1),h' y,h' (y+1)]

end
end KPZ.PressureBlocks
