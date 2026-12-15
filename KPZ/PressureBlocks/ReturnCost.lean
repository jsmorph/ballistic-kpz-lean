module

public import KPZ.PressureBlocks.Return

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Calibration Real Barrier

variable {t : ℝ≥0} {ω ν : Slice} {a M : ℝ} {n : ℕ}

def positive (t : ℝ≥0) (ω : Slice) := max (Q0 t 0 0 ω) 0
def expected (t : ℝ≥0) := ∫ ω, positive t ω ∂clocks t

theorem positive_nn (t : ℝ≥0) (ω : Slice) : 0 ≤ positive t ω := le_max_right _ _
theorem expected_nn (t : ℝ≥0) : 0 ≤ expected t := integral_nonneg (positive_nn t)

@[fun_prop] theorem positive_measurable (t : ℝ≥0) : Measurable (positive t) :=
  (measurable_Q0 _ _ _).max measurable_const

theorem positive_bound (t : ℝ≥0) (ω : Slice) : positive t ω ≤ speed*t :=
  max_le (sub_le_self _ (score0_nonneg _ _ _)) (mul_nonneg speed_pos.le t.coe_nonneg)

theorem positive_integrable (t : ℝ≥0) : Integrable (positive t) (clocks t) := by
  apply (integrable_const (speed*t)).mono (positive_measurable t).aestronglyMeasurable
  filter_upwards with ω
  rw [norm_of_nonneg (positive_nn t ω)]
  exact (positive_bound _ _).trans (le_norm_self _)

theorem positive_square (t : ℝ≥0) :
    Integrable (fun ω => positive t ω ^ 2) (clocks t) := by
  simp only [sq]
  apply (positive_integrable t).mul_bdd (c := speed*t)
    (positive_measurable t).aestronglyMeasurable
  filter_upwards with ω
  rw [norm_of_nonneg (positive_nn t ω)]
  exact positive_bound _ _

theorem positive_min (t : ℝ≥0) (ha : 0 ≤ a) :
    Integrable (fun ω => min (positive t ω) a) (clocks t) := by
  apply (positive_integrable t).mono ((positive_measurable _).min measurable_const).aestronglyMeasurable
  filter_upwards with ω
  rw [norm_of_nonneg (le_min (positive_nn _ _) ha),norm_of_nonneg (positive_nn _ _)]
  exact min_le_left _ _

theorem score0_of_leg {x y : ℤ} {D : Box} {k : ℕ} (hd : FiniteDepth ω x)
    (h : Leg (ω D) x y k) : (k:ℝ) ≤ score0 x y ω := by
  have hh := (Reversal.score_threshold (k := k) (y := y) hd).mpr ⟨D,h⟩
  obtain ⟨l,hl,hkl⟩ := Intervals.score_above hh
  rw [score0_eq hl]
  exact Nat.cast_le.mpr hkl

theorem return_witness (ω : Slice) :
    ∃ (D : Box) (k : ℕ), Leg (ω D) 0 0 k ∧ score0 0 0 ω = k := by
  cases hs : passageScore 0 0 ω using WithBot.recBotCoe with
  | bot => exact ⟨∅,0,Leg.wait _ _,by simp [score0,hs]⟩
  | coe k =>
    obtain ⟨D,w,hp,he,hk⟩ := score_has_path hs
    exact ⟨D,k,⟨w,hp,he,hk.ge⟩,score0_eq hs⟩

theorem return_join (hω : Consistent ω) (hν : Consistent ν)
    (hd : FiniteDepth (join (ω,ν)) 0) (t : ℝ≥0) :
    Q0 (t+t) 0 0 (join (ω,ν)) ≤ Q0 t 0 0 ω + Q0 t 0 0 ν := by
  obtain ⟨D,k,hk,he⟩ := return_witness ω
  obtain ⟨E,l,hl,hf⟩ := return_witness ν
  have h : Leg (join (ω,ν) (D ∪ E)) 0 0 (k+l) :=
    (hk.mono (hω.sublist Finset.subset_union_left)).append (hl.mono (hν.sublist Finset.subset_union_right))
  have hs := score0_of_leg hd h
  rw [Nat.cast_add] at hs
  simp only [Q0,NNReal.coe_add,he,hf]
  linarith

theorem return_offer (hd : FiniteDepth ω 0) (hw : ω ∈ offer t 0 0 (-a)) :
    Q0 t 0 0 ω ≤ -a := by
  obtain ⟨D,k,hk,h⟩ := hw
  exact (sub_le_sub_left (score0_of_leg hd hk) _).trans h.le

theorem square_of_norm (h : Response.NormBound (grid 1 n) (cost {0} {0}) 2 M) :
    (∫ ω, positive n ω ^ 2 ∂clocks n) ≤ M^2 := by
  have hm : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) := by
    simpa using (slab_law (Nat.zero_le n) le_rfl)
  have hh := h.mul (r := 1) h
  rw [← integral_preserving hm ((positive_measurable _).pow_const 2),sq]
  apply le_trans _ ((abs_le.mp (hh.mean le_rfl)).2)
  apply integral_mono_ae (hm.integrable_comp_of_integrable (positive_square _))
    (hh.finite.integrable le_rfl)
  filter_upwards [hm.quasiMeasurePreserving.ae (finite_depth n)] with ω hd
  have hp : positive n (slab 0 n ω) ≤ cost {0} {0} ω :=
    max_le (score_le_cost (hd _)) (capped_nonneg _ _)
  simpa only [Function.comp_apply,Pi.mul_apply,sq] using
    pow_le_pow_left₀ (positive_nn _ _) hp 2


def clipped (t : ℝ≥0) (a : ℝ) := ∫ ω, min (positive t ω) a ∂clocks t

theorem expected_lower (t : ℝ≥0) (a : ℝ) :
    (clocks t).real (offer t 0 0 (-a)) * a ≤ expected t := by
  let E := offer t 0 0 (-a)
  have he : MeasurableSet E := offer_measurable _ _ _ _
  have h : (∫ ω, Q0 t 0 0 ω + E.indicator (fun _ => a) ω ∂clocks t) ≤ expected t := by
    apply integral_mono_ae ((Q0_integrable _ _ _).add ((integrable_const _).indicator he))
      (positive_integrable _)
    filter_upwards [finite_depth t] with ω hd
    simp only [Pi.add_apply]
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      exact le_trans (by linarith [return_offer (hd 0) hw]) (positive_nn _ _)
    rw [Set.indicator_of_notMem hw,add_zero]
    exact le_max_left _ _
  rw [integral_add (Q0_integrable _ _ _) ((integrable_const _).indicator he),Q0_mean,
    sub_zero,integral_indicator_const _ he,smul_eq_mul] at h
  exact (le_add_of_nonneg_left (B_nonneg _ _)).trans h

theorem expected_drop (t : ℝ≥0) (ha : 0 ≤ a) :
    expected (t+t) ≤ 2*expected t - (clocks t).real (offer t 0 0 (-a)) * clipped t a := by
  let E := offer t 0 0 (-a)
  let f := E.indicator (fun _ => (1:ℝ))
  let g := fun ω => min (positive t ω) a
  let μ := clocks t
  have he : MeasurableSet E := offer_measurable _ _ _ _
  have hf : Integrable f μ := (integrable_const _).indicator he
  have hg : Integrable g μ := positive_min _ ha
  have hj := join_clocks t t
  have hi : Integrable (fun x : Slice × Slice => positive t x.1 + positive t x.2) (μ.prod μ) :=
    ((positive_integrable t).comp_fst _).add ((positive_integrable t).comp_snd _)
  have h : expected (t+t) ≤
      ∫ x : Slice × Slice, positive t x.1 + positive t x.2 - f x.1 * g x.2 ∂μ.prod μ := by
    rw [expected,← integral_preserving hj (positive_measurable _)]
    apply integral_mono_ae (hj.integrable_comp_of_integrable (positive_integrable _))
      (hi.sub (hf.mul_prod hg))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (clocks_consistent t),
      Measure.quasiMeasurePreserving_snd.ae (clocks_consistent t),
      Measure.quasiMeasurePreserving_fst.ae (finite_depth t),
      hj.quasiMeasurePreserving.ae (finite_depth _)] with x hω hν hd hd'
    have hh := return_join hω hν (hd' _) t
    change positive (t+t) (join x) ≤ positive t x.1 + positive t x.2 - f x.1 * g x.2
    by_cases hw : x.1 ∈ E
    · rw [show f x.1 = 1 from Set.indicator_of_mem hw _,one_mul]
      have hy : g x.2 ≤ positive t x.2 := min_le_left _ _
      have ha' : g x.2 ≤ a := min_le_right _ _
      apply max_le
      · linarith only [return_offer (hd 0) hw,hh,positive_nn t x.1,ha',
          show Q0 t 0 0 x.2 ≤ positive t x.2 from le_max_left _ _]
      linarith only [hy,positive_nn t x.1]
    rw [show f x.1 = 0 from Set.indicator_of_notMem hw _,zero_mul,sub_zero]
    exact max_le (hh.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (add_nonneg (positive_nn _ _) (positive_nn _ _))
  rw [integral_sub hi (hf.mul_prod hg),integral_prod_mul,
    integral_add ((positive_integrable t).comp_fst _) ((positive_integrable t).comp_snd _),
    integral_fun_fst,integral_fun_snd,probReal_univ,one_smul] at h
  unfold f at h
  rw [integral_indicator_const _ he,smul_eq_mul,mul_one] at h
  rw [two_mul]
  exact h


theorem expected_le_clipped (t : ℝ≥0) (ha : 0 < a) {D : ℝ} (hD : 0 < D) :
    D*a*expected t ≤ D*a*((1+D)*clipped t a) + ∫ ω, positive t ω ^ 2 ∂clocks t := by
  have hh : (∫ ω, D*a*positive t ω ∂clocks t) ≤ ∫ ω,
      D*a*((1+D)*min (positive t ω) a) + positive t ω ^ 2 ∂clocks t := by
    apply integral_mono ((positive_integrable t).const_mul _)
      ((((positive_min t ha.le).const_mul _).const_mul _).add (positive_square _))
    intro ω
    simp only [Pi.add_apply]
    have hp := positive_nn t ω
    rcases le_total (positive t ω) a with h|h
    · rw [min_eq_left h]
      exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp (le_add_of_nonneg_right hD.le))
        (mul_pos hD ha).le).trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [min_eq_right h]
    linarith only [sq_nonneg (D*a-positive t ω),sq_nonneg (positive t ω),mul_nonneg hD.le
      (sq_nonneg a),sq_nonneg (D*a)]
  rw [integral_const_mul,integral_add (((positive_min t ha.le).const_mul _).const_mul _)
    (positive_square _),integral_const_mul,integral_const_mul] at hh
  exact hh

theorem strict_drop {p : ℝ} (hp : 0 < p) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ≥0, ∀ a : ℝ, 0 < a →
      p ≤ (clocks t).real (offer t 0 0 (-a)) →
      (∫ ω, positive t ω ^ 2 ∂clocks t) ≤ (M*a)^2 →
      expected (t+t) ≤ 2*expected t - c*a := by
  let D := 2*M^2/p
  have hD : 0 < D := by unfold D; positivity
  have he : D*p = 2*M^2 := div_mul_cancel₀ _ hp.ne'
  refine ⟨p*(p/2/(1+D)),by positivity,?_⟩
  intro t a ha hs hb
  have hc := (mul_le_mul_of_nonneg_right hs ha.le).trans (expected_lower _ _)
  have hd : p/2/(1+D)*a ≤ clipped t a := by
    rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
    apply le_of_mul_le_mul_left _ (mul_pos hD ha)
    linarith only [expected_le_clipped t ha hD,hb,
      mul_le_mul_of_nonneg_left hc (mul_pos hD ha).le,congrArg (·*a^2) he]
  apply (expected_drop t ha.le).trans
  rw [mul_assoc p]
  exact sub_le_sub_left (mul_le_mul hs hd (by positivity) measureReal_nonneg) _

end
end KPZ.PressureBlocks
