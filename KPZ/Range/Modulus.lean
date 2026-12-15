module

public import KPZ.Range.Theorem
public import KPZ.Comparison.Perturb.Theorem

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {s : ℝ≥0} {C p r D A U H G R q v d t : ℝ} {i j o : ℤ} {S : Set ℝ}
  {ω : Slice} {ρ : Timeline} {B : Box} {m k : ℕ} {w : List Move}
variable {L ε δ : ℝ} {ν : Slice} {h : ℝ≥0} {x y x' y' : ℤ}

theorem choose_ratio (hC : 0 < C) (hp : 0 < p) (hr : 1 ≤ r) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ s : ℝ≥0 in atTop, ∃ h : ℝ≥0, 1 ≤ h ∧
      spatialWidth s/R ≤ spatialWidth h ∧ C*bracket s h r^p*beta h ≤ ε*beta s := by
  obtain ⟨c,η,hc,hη,h⟩ := error_decay beta_growth hp
  let W := r+log 3+log 2
  have ht := (tendsto_rpow_neg_atTop hη).const_mul (C*c*W^p)
  rw [mul_zero] at ht
  obtain ⟨R,hR,h₀⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hε)).exists
  refine ⟨R,hR,?_⟩
  have hr' := zero_lt_one.trans_le hR
  filter_upwards [eventually_ge_atTop R.toNNReal] with s hs
  have hs' : R ≤ s := by simpa [hr'.le] using NNReal.coe_le_coe.mpr hs
  have hs₀ := NNReal.coe_pos.mp (hr'.trans_le hs')
  let t := s/R.toNNReal
  have ht₀ : (t:ℝ) = (s:ℝ)/R := by simp [t,hr'.le]
  have ht₁ : 1 ≤ t := by rw [← NNReal.one_le_coe,ht₀,one_le_div hr']; exact hs'
  have ht₂ : t ≤ s := by
    rw [← NNReal.coe_le_coe,ht₀]
    exact div_le_self s.coe_nonneg hR
  refine ⟨t,ht₁,?_,?_⟩
  · rw [div_le_iff₀ hr',mul_comm]
    exact compare_width hs₀ (zero_lt_one.trans_le ht₁) hR
      (by rw [ht₀,mul_div_cancel₀ _ hr'.ne'])
  have h₁ : Comparison.Shape.weight s s 0 r = W := by
    simp [Comparison.Shape.weight,W,div_self (NNReal.coe_pos.mpr hs₀).ne',
      show (2:ℝ)+1 = 3 by norm_num]
  have h₂ : bracket s t r ≤ Comparison.Shape.weight s t 0 r :=
    le_add_of_nonneg_right (log_two_add (by simp))
  have h₃ := rpow_le_rpow (zero_le_one.trans (hr.trans (bracket_ge _ _ _))) h₂ hp.le
  have h₄ := (mul_le_mul_of_nonneg_right h₃ (beta_pos _).le).trans (h s t s hs₀ ht₁ ht₂ 0 r hr)
  rw [errorScale,h₁,ht₀,div_div_cancel₀ (NNReal.coe_pos.mpr hs₀).ne'] at h₄
  linarith only [mul_le_mul_of_nonneg_left h₄ hC.le,mul_lt_mul_of_pos_right h₀ (beta_pos s)]

def Stable (s : ℝ≥0) (L A R ε : ℝ) (ω : Slice) :=
  (∀ x, FiniteDepth ω x) ∧
  (∀ x y, Near s L x → Near s L y → |Q0 s x y ω| ≤ A*beta s) ∧
  (∀ x y x' y', Near s L x → Near s L y → Near s L x' → Near s L y' →
    |(x':ℝ)-x| ≤ spatialWidth s / R → |(y':ℝ)-y| ≤ spatialWidth s / R →
    |Q0 s x' y' ω - Q0 s x y ω| ≤ ε*beta s)

theorem measurable_Stable (s : ℝ≥0) (L A R ε : ℝ) :
    MeasurableSet {ω | Stable s L A R ε ω} := by
  simp only [Stable,FiniteDepth,Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun n =>
      MeasurableSet.iInter fun B => ?_
    exact (show MeasurableSet {l : History | depth l i ≤ n} from
      MeasurableSet.of_discrete).preimage (measurable_pi_apply B)
  · repeat' refine MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (by fun_prop) measurable_const
  · repeat' refine MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (by fun_prop) measurable_const

theorem stable (hL : 1 ≤ L) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ A R : ℝ, 0 < A ∧ 1 ≤ R ∧ ∀ᶠ s : ℝ≥0 in atTop,
      Except (clocks s) δ (Stable s L A R ε) := by
  have hq : Cone (1/2) := ⟨by norm_num,by norm_num⟩
  have he : (1:ℝ)/2 ≤ 1 := by norm_num
  obtain ⟨C,p,hC,hp,hm⟩ := master estimates hq (by norm_num : (0:ℝ) < 1/2) he
  obtain ⟨M,hM,hc⟩ := compact estimates hq le_rfl he (zero_lt_one.trans_le hC)
    (zero_lt_one.trans_le hp) hL
  obtain ⟨D,q,hD,hq',hu⟩ := Comparison.Perturb.perturbation estimates hL
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul (C+D)
  rw [mul_zero] at ht
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hδ)).exists
  obtain ⟨R,hR,ht⟩ := choose_ratio (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hq') hr hε
  refine ⟨M*r^p,R,by have := zero_lt_one.trans_le hr; positivity,hR,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with s ht hs
  obtain ⟨t,ht,h₀,h₁⟩ := ht
  apply project (measurable_Stable _ _ _ _ _)
  apply (((hm _ (cuts_countable s) s hs r hr).and
    (hu _ (cuts_countable s) s hs r hr)).mono (by rw [← add_mul]; exact hr'.le)).eventually
  have hs₀ := zero_lt_one.trans_le hs
  have hcmp {i o : ℤ} (hi : Near s L i) (ho : Near s L o) :
      Compact (cuts s) s L 0 s i o :=
    ⟨⟨start_mem s,finish_mem s,neg_nonpos.mpr s.coe_nonneg,NNReal.coe_pos.mpr hs₀,le_rfl⟩,
      by rw [sub_zero]; exact le_mul_of_one_le_left s.coe_nonneg hL,hi,ho⟩
  filter_upwards [(full_law s).quasiMeasurePreserving.ae (finite_depth s)] with ρ hd h
  obtain ⟨h₂,h₃⟩ := h
  refine ⟨hd,?_,?_⟩
  · intro i o hi ho
    simpa [passage,duration] using hc hs hr h₂ (hcmp hi ho)
  intro x y x' y' hx hy hx' hy' h₄ h₅
  have hh : Comparison.Perturb.Pair (cuts s) s t L 0 s 0 s x y x' y' :=
    ⟨hcmp hx hy,hcmp hx' hy',by simp,by simp,h₄.trans h₀,h₅.trans h₀⟩
  simpa [passage,duration] using (h₃ ht hh).trans h₁

end
end KPZ.Range
