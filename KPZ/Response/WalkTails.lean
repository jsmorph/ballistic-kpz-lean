module

public import KPZ.Response.GaussianNorm
public import KPZ.Response.PathCosts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open scoped ENNReal

theorem NormBound.tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {C r u : ℝ} {m : ℕ} (h : NormBound μ X m (C*r))
    (hm : 0 < m) (hr : 0 < r) (hu : 0 < u) :
    μ.real {x | u*r < |X x|} ≤ C^m / u^m := by
  have hi := h.finite.integrable_norm_pow hm.ne'
  have hh := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => pow_nonneg (norm_nonneg (X x)) m) hi ((u*r)^m)
  have hn := pow_le_pow_left₀ lpNorm_nonneg h.bound m
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness)
    h.finite.aestronglyMeasurable,ENNReal.toReal_natCast] at hn
  simp only [rpow_natCast] at hn
  rw [rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hm.ne'] at hn
  have hs : {x | u*r < |X x|} ⊆ {x | (u*r)^m ≤ ‖X x‖^m} :=
    by
      intro x hx
      change (u*r)^m ≤ ‖X x‖^m
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity) (le_of_lt hx) _
  apply (measureReal_mono hs).trans
  have he := hh.trans hn
  nth_rw 1 [mul_pow] at he
  rw [mul_pow C r,mul_right_comm] at he
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact le_of_mul_le_mul_right he (pow_pos hr m)

def Diffusive (μ : Measure Heights) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ, NormBound μ (walk x) m (C * √(x.natAbs:ℝ))

theorem diffusive_walk (V : ℝ≥0) : Diffusive (walkLaw V) := by
  intro m _
  have h := normalNorm_nonneg V m
  refine ⟨normalNorm V m + 1,by positivity,?_⟩
  intro x
  exact (walk_norm V x (by finiteness)).mono
    (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))

def largeWalk (R : ℕ) (u : ℝ) : Set Heights :=
  {x | ∃ i ∈ window 0 R, u * √(R:ℝ) < |walk i x|}

theorem largeWalk_measurable (R : ℕ) (u : ℝ) : MeasurableSet (largeWalk R u) := by
  simp only [largeWalk,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (show Measurable (fun x => |walk i x|) by fun_prop))

variable {R r : ℕ} {u : ℝ} {x : Heights}

private theorem largeWalk_near (hR : 3*r ≤ 2*R)
    (hu : 0 < u) (hx : x ∈ largeWalk R u) (hr' : R ≤ 2*r) :
    ∃ i : ℤ, i ∈ ({(r:ℤ),-(r:ℤ)} : Finset ℤ) ∧
      (u/16 * √(r:ℝ) < |walk i x| ∨ translate i x ∈ largeWalk r (9*u/8)) := by
  obtain ⟨y,hy,hs⟩ := hx
  rw [mem_window,sub_zero] at hy
  have h₁ : 19/16 * √(r:ℝ) ≤ √(R:ℝ) := by
    rw [le_sqrt (by positivity) (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith [show 3*(r:ℝ) ≤ 2*R by exact_mod_cast hR, Nat.cast_nonneg (α := ℝ) r]
  have h₂ : ∃ i : ℤ, i ∈ ({(r:ℤ),-(r:ℤ)} : Finset ℤ) ∧ (y-i).natAbs ≤ r := by
    by_cases hh : 0 ≤ y
    · exact ⟨r,by simp,by omega⟩
    · exact ⟨-r,by simp,by omega⟩
  obtain ⟨i,hi,hy'⟩ := h₂
  refine ⟨i,hi,or_iff_not_imp_left.mpr fun he => ?_⟩
  refine ⟨y-i,by rwa [mem_window,sub_zero],?_⟩
  rw [walk_translate,sub_add_cancel]
  have ha := abs_sub_le (walk y x) (walk i x) 0
  simp only [sub_zero] at ha
  linarith [mul_le_mul_of_nonneg_left h₁ hu.le,le_of_not_gt he]

variable {μ : Measure Heights} [IsProbabilityMeasure μ] {m : ℕ} {C : ℝ}

private theorem walk_step_bound
    (ht : ∀ i, MeasurePreserving (translate i) μ μ)
    (hc : ∀ i, NormBound μ (walk i) m (C * √(i.natAbs:ℝ)))
    (hm : 0 < m) (hr : 0 < r) (hR : 3*r ≤ 2*R) (hr' : R ≤ 2*r) (hu : 0 < u) :
    μ.real (largeWalk R u) ≤
      2 * (C^m / (u/16)^m + μ.real (largeWalk r (9*u/8))) := by
  let I : Finset ℤ := {(r:ℤ),-(r:ℤ)}
  let E (i : ℤ) := {x | u/16 * √(r:ℝ) < |walk i x|}
  let F (i : ℤ) := translate i ⁻¹' largeWalk r (9*u/8)
  have hsub : largeWalk R u ⊆ ⋃ i ∈ I, E i ∪ F i := by
    intro x hx
    obtain ⟨i,hi,hs⟩ := largeWalk_near hR hu hx hr'
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hs⟩⟩
  have he (i : ℤ) (hi : i ∈ I) :
      μ.real (E i ∪ F i) ≤ C^m / (u/16)^m + μ.real (largeWalk r (9*u/8)) := by
    have hi' : i.natAbs = r := by
      simp only [I,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> simp
    have hh := hc i
    rw [hi'] at hh
    exact (measureReal_union_le _ _).trans
      (add_le_add (hh.tail hm (by positivity) (by positivity))
        ((ht i).measureReal_preimage (largeWalk_measurable r _).nullMeasurableSet).le)
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum he).trans
  have hI : I.card = 2 := by
    unfold I
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    simp
  rw [Finset.sum_const,nsmul_eq_mul,hI,Nat.cast_ofNat]

private theorem walk_base (hm : 0 < m) (hu : 0 < u) (hC : 0 < C)
    (hc : ∀ i, NormBound μ (walk i) m (C * √(i.natAbs:ℝ))) :
    μ.real (largeWalk 1 u) ≤ 3*C^m/u^m := by
  let E := fun i => {x : Heights | u * √((1:ℕ):ℝ) < |walk i x|}
  have hsub : largeWalk 1 u ⊆ ⋃ i ∈ window 0 1, E i := by
    rintro x ⟨i,hi,hx⟩
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩
  have he (i : ℤ) (hi : i ∈ window 0 1) : μ.real (E i) ≤ C^m/u^m := by
    rw [mem_window,sub_zero] at hi
    have hb := (hc i).mono
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hi)) hC.le)
    exact hb.tail hm (by positivity) hu
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum he).trans
  rw [Finset.sum_const,nsmul_eq_mul,window_card]
  norm_num [mul_div_assoc]

/-- A maximal estimate for pinned walks, using only one-site moments and
invariance of the increment law under shifts. -/
theorem Diffusive.maximal (h : Diffusive μ) (ht : ∀ i, MeasurePreserving (translate i) μ μ)
    (hm : 24 ≤ m) : ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R →
      ∀ u : ℝ, 0 < u → μ.real (largeWalk R u) ≤ K/u^m := by
  have hm' : 0 < m := by omega
  obtain ⟨C,hC,hc⟩ := h m hm'
  let K := 4*C^m*16^m
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro hR u hu
    by_cases hs : R = 1
    · subst R
      apply (walk_base hm' hu hC hc).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact le_trans (by linarith [pow_pos hC m] : 3*C^m ≤ 4*C^m)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    let r := (R+1)/2
    have hr : 0 < r := by unfold r; omega
    have h₁ : 3*r ≤ 2*R := by unfold r; omega
    have h₂ : R ≤ 2*r := by unfold r; omega
    have h₃ := ih r (by omega) hr (9*u/8) (by positivity)
    apply (walk_step_bound ht hc hm' hr h₁ h₂ hu).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃) (by norm_num : (0:ℝ) ≤ 2)).trans
    have h₄ : 4 ≤ (9/8:ℝ)^m := le_trans (by norm_num)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) hm)
    have h₅ : K/(9*u/8)^m ≤ K/(4*u^m) := by
      apply div_le_div_of_nonneg_left hK.le (by positivity)
      rw [show 9*u/8 = 9/8*u by ring,mul_pow]
      exact mul_le_mul_of_nonneg_right h₄ (by positivity)
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₅) (by norm_num : (0:ℝ) ≤ 2)).trans
    unfold K
    rw [div_pow]
    exact le_of_eq (by field_simp; ring)

end Response

end
end KPZ
